# Executable immediate-assertion warning refusal

The extractor refuses an immediate assertion whose executable failure action
contains `$warning`. IEEE 1800-2023 sections 16.3 and 20.10 make that
 diagnostic observable, while the retained self-check stream has no warning
channel. Ordinary standalone `$warning` calls and unreachable warning actions
remain admitted.
