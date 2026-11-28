"""Emit the one-file proof that imports the proposed parent once it is merged."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
source = (root / "ForcedFiveH1.lean").read_text()
credit = "-- Complete kernel proof of H1"
marker = "-- H1 copied verbatim from the head of PR #39419."
proof = source[source.index(credit):source.index(marker)]
theorem = source[source.index("theorem OMA.solution :"):source.index("#print axioms OMA.solution")]
parent = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1"
sys.stdout.write(f"import {parent}\n\n{proof}{theorem}")
