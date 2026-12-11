#!/usr/bin/env python3
"""Clean-room C++ kernel fixtures for the class-layout metadata wall."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

CASES = [
    (
        "plane-free",
        """\
using uint64_t = unsigned long long;
namespace clean_wire {
struct Planes { uint64_t value; uint64_t unknown; };
constexpr uint64_t tail_mask(unsigned width) {
  return width == 64 ? ~uint64_t{0} : ((uint64_t{1} << width) - uint64_t{1});
}
constexpr Planes resolve_two(Planes left, Planes right, unsigned width) {
  const uint64_t left_z = left.value & left.unknown;
  const uint64_t right_z = right.value & right.unknown;
  const uint64_t both_z = left_z & right_z;
  const uint64_t known_pair = ~left_z & ~right_z & ~left.unknown & ~right.unknown;
  const uint64_t equal_pair = ~(left.value ^ right.value);
  return {((both_z | (known_pair & equal_pair)) & tail_mask(width)),
          ((both_z | (~(known_pair & equal_pair))) & tail_mask(width))};
}
}
int main() {
  constexpr clean_wire::Planes first{0x05, 0x00};
  constexpr clean_wire::Planes second{0x01, 0x00};
  constexpr auto result = clean_wire::resolve_two(first, second, 6);
  return static_cast<int>((result.value ^ (result.unknown << 1)) & 255);
}
""",
        51,
    ),
    (
        "plane-member",
        """\
using uint64_t = unsigned long long;
namespace clean_member {
struct Word {
  uint64_t value;
  uint64_t unknown;
  constexpr Word masked(unsigned width) const {
    const uint64_t mask = width == 64 ? ~uint64_t{0}
                                      : ((uint64_t{1} << width) - uint64_t{1});
    return {value & mask, unknown & mask};
  }
};
constexpr Word choose(Word first, Word second, uint64_t selector,
                      unsigned width) {
  const uint64_t mask = width == 64 ? ~uint64_t{0}
                                    : ((uint64_t{1} << width) - uint64_t{1});
  const uint64_t chosen = selector & mask;
  return {((first.value & ~chosen) | (second.value & chosen)) & mask,
          ((first.unknown & ~chosen) | (second.unknown & chosen)) & mask};
}
}
int main() {
  constexpr clean_member::Word first{0x2a, 0x10};
  constexpr clean_member::Word second{0x15, 0x00};
  constexpr auto selected = clean_member::choose(first, second, 0x0f, 6);
  constexpr auto result = selected.masked(5);
  return static_cast<int>((result.value + (result.unknown << 2)) & 255);
}
""",
        69,
    ),
    (
        "plane-pipeline",
        """\
using uint64_t = unsigned long long;
namespace clean_pipeline {
struct Planes {
  uint64_t value;
  uint64_t unknown;
  constexpr Planes with_tail(unsigned width) const {
    const uint64_t mask = width == 64 ? ~uint64_t{0}
                                      : ((uint64_t{1} << width) - uint64_t{1});
    return {value & mask, unknown & mask};
  }
};
constexpr Planes merge_known(Planes first, Planes second, unsigned width) {
  const uint64_t mask = width == 64 ? ~uint64_t{0}
                                    : ((uint64_t{1} << width) - uint64_t{1});
  const uint64_t disagreement = (first.value ^ second.value) & mask;
  const uint64_t uncertainty = (first.unknown | second.unknown | disagreement) & mask;
  return {first.value & ~uncertainty, uncertainty};
}
constexpr Planes pipeline(Planes first, Planes second) {
  return merge_known(first.with_tail(7), second.with_tail(7), 7).with_tail(6);
}
}
int main() {
  constexpr clean_pipeline::Planes first{0x7f, 0x00};
  constexpr clean_pipeline::Planes second{0x3f, 0x08};
  constexpr auto result = clean_pipeline::pipeline(first, second);
  return static_cast<int>((result.value ^ (result.unknown << 3)) & 255);
}
""",
        119,
    ),
]


def run(command, *, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True,
                          text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-kernel-fixture-wall-") as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = run([str(binary)], timeout=30)
                if native.returncode != expected:
                    raise SystemExit(name + ": native result changed")
            result = run([str(LEANC), "--lang", "c++", str(path),
                          "--cache", str(work / "cache"), "--fuel", "4096",
                          "--compare", "--json"])
            if result.returncode != 2:
                raise SystemExit(name + ": expected front-door refusal\n" +
                                 result.stdout + result.stderr)
            detail = result.stdout + result.stderr
            if "C++ namespace declarations are not converted" not in detail:
                raise SystemExit(name + ": refusal boundary changed\n" + detail)
    print("C++ kernel fixture wall: 3 loud REFUSE, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
