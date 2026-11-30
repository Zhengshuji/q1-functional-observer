import Q1Paper.PaperI.API

/-!
Q1Paper/PaperII/Bridges/PaperI/API.lean

The single door from Paper II to Paper I.

`Q1Paper.PaperI.API` is the curated surface Paper I offers; this module forwards it, and it is
the only file under `PaperII/` allowed to import `Q1Paper.PaperI.*` directly (the import-graph
check enforces that).  Everything else in Paper II — `Reduction/Definitions`, the real designs,
FIND — imports this module, so the dependency direction is visible in the directory tree and not
just in a comment.

Importing is transitive in Lean, so the body is empty on purpose: a declaration added here would
grow Paper II's API without Paper I knowing.
-/
