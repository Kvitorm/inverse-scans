# Checking the Lean sources

Use Lean 4.24.0 (commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and the bundled Lake lockfile. The Mathlib commit is f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Retain all nine resolved package revisions in lake-manifest.json. The project has no default proof build target.

Use a clean copy with the locked dependencies already compiled. On a fresh machine with network access, the proposed preparation command is “lake exe cache get” in this directory with the supplied lockfile. Recheck the pins against the manifest. For a prepared offline installation omit that step. From this directory with Python 3.10 or later run

    lake env lean --version
    lake env python3 check.py

The script compiles files in module_order.json order into a new directory and logs each command, output and exit status. No compiled files should be present beside the sources. The original proof runs used these 18 exact proof files in a larger local build. In a separate offline replay with the pinned, precompiled dependencies, the portable launcher compiled all 18 modules and PublicCheck.lean in a clean copy of the renamed project.

Check 307 assumption reports including all 72 entries of ../theorems.json, with only propext, Classical.choice and Quot.sound or no axioms. Compare the elaborated statements against the manuscript. The compiler cannot decide whether formal statements capture the intended claims.
