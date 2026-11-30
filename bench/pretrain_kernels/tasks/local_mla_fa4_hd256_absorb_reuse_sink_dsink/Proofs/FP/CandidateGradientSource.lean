import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev target := Kernels.candidate.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem floating_negation (names : Renaming) {shape : TileShape} (dtype : FloatDType)
    {a b : Op dtype.toTileDType shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.negFloat dtype a) (.negFloat dtype b) := by
  constructor
  · intro α _ M p s
    change (do
      let v ← FP.Structural.evalOp M p b (relabel names s)
      pure (fun i => ofFloat dtype (M.unary p (.neg dtype) (toFloat dtype (v i))))) =
      (do
        let v ← FP.Structural.evalOp M p a s
        pure (fun i => ofFloat dtype (M.unary p (.neg dtype) (toFloat dtype (v i)))))
    rw [inside.evaluation M p s]
  · intro α _ M p limits s
    conv_lhs => rw [Safety.safeOp.eq_def]
    conv_rhs => rw [Safety.safeOp.eq_def]
    exact inside.safety M p limits s

namespace First

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r88_value", "r94_value"),
   ("r88_z", "r94_z"),
   ("r89_lane", "r95_lane"),
   ("r89_value", "r95_value"),
   ("r89_z", "r95_z"),
   ("r90_value", "r96_value"),
   ("r90_z", "r96_z"),
   ("r91_value", "r97_value"),
   ("r91_z", "r97_z"),
   ("r92_value", "r98_value"),
   ("r92_z", "r98_z"),
   ("r93_value", "r99_value"),
   ("r93_z", "r99_z"),
   ("r94_lane", "r100_lane"),
   ("r88_value", "r100_value"),
   ("r88_z", "r100_z"),
   ("r89_value", "r101_value"),
   ("r89_z", "r101_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_10", "candidate_vcat_5"),
   ("candidate_vmul_25", "candidate_vmul_23"),
   ("candidate_vmul_29", "candidate_vmul_27"),
   ("candidate_vsub_9", "candidate_vsub_7"),
   ("candidate_vto_copy_46", "candidate_vto_copy_38"),
   ("candidate_vto_copy_47", "candidate_vto_copy_39"),
   ("candidate_vto_copy_51", "candidate_vto_copy_43")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_10", "candidate_vexp_1", "candidate_vmul_25", "candidate_vmul_29",
   "candidate_vneg", "candidate_vsub_9", "candidate_vsum_1", "candidate_vsum_2",
   "candidate_vto_copy_18", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_51"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 466 21) (slice target 510 21) := by
  prove_reduction_correspondence

private theorem binding₂a :
    ProgramCorrespondence names (slice donor 487 16) (slice target 531 16) := by
  prove_reduction_correspondence

private theorem binding₂b :
    ProgramCorrespondence names (slice donor 503 5) (slice target 547 5) := by
  refine .cons ?_ (.cons ?_ ?_)
  · prove_reduction_correspondence
  · first | apply (compute_assignment _ .fp32) | apply assignment_between
    · rfl
    · try apply precision_scope
      apply (floating_negation _ .real)
      prove_reduction_correspondence
  · prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 487 21) (slice target 531 21) := by
  have a : slice donor 487 16 ++ slice donor 503 5 = slice donor 487 21 := rfl
  have b : slice target 531 16 ++ slice target 547 5 = slice target 531 21 := rfl
  exact a ▸ b ▸ join binding₂a binding₂b

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 21) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 487 21) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 466 21 ++ slice donor 487 21 = slice donor 466 42 := rfl

private theorem target_layout :
    slice target 510 21 ++ slice target 531 21 = slice target 510 42 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 466 42) (slice target 510 42) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 42) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 466 42) (relabel names.symm s) t) :
    Trace M limits (slice target 510 42) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r100_value", "r106_value"),
   ("r100_z", "r106_z"),
   ("r101_value", "r107_value"),
   ("r101_z", "r107_z"),
   ("r102_value", "r108_value"),
   ("r102_z", "r108_z"),
   ("r103_value", "r109_value"),
   ("r103_z", "r109_z"),
   ("r104_lane", "r110_lane"),
   ("r104_value", "r110_value"),
   ("r104_z", "r110_z"),
   ("r105_value", "r111_value"),
   ("r105_z", "r111_z"),
   ("r98_value", "r104_value"),
   ("r98_z", "r104_z"),
   ("r99_lane", "r105_lane"),
   ("r99_value", "r105_value"),
   ("r99_z", "r105_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_10", "candidate_vcat_5"),
   ("candidate_vmul_31", "candidate_vmul_29"),
   ("candidate_vmul_35", "candidate_vmul_33"),
   ("candidate_vsub_13", "candidate_vsub_11"),
   ("candidate_vto_copy_55", "candidate_vto_copy_47"),
   ("candidate_vto_copy_56", "candidate_vto_copy_48"),
   ("candidate_vto_copy_60", "candidate_vto_copy_52")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_10", "candidate_vexp_3", "candidate_vmul_31", "candidate_vmul_35",
   "candidate_vneg_1", "candidate_vsub_13", "candidate_vsum_3", "candidate_vsum_4",
   "candidate_vto_copy_18", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_60"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 518 21) (slice target 562 21) := by
  prove_reduction_correspondence

private theorem binding₂a :
    ProgramCorrespondence names (slice donor 539 16) (slice target 583 16) := by
  prove_reduction_correspondence

private theorem binding₂b :
    ProgramCorrespondence names (slice donor 555 5) (slice target 599 5) := by
  refine .cons ?_ (.cons ?_ ?_)
  · prove_reduction_correspondence
  · first | apply (compute_assignment _ .fp32) | apply assignment_between
    · rfl
    · try apply precision_scope
      apply (floating_negation _ .real)
      prove_reduction_correspondence
  · prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 539 21) (slice target 583 21) := by
  have a : slice donor 539 16 ++ slice donor 555 5 = slice donor 539 21 := rfl
  have b : slice target 583 16 ++ slice target 599 5 = slice target 583 21 := rfl
  exact a ▸ b ▸ join binding₂a binding₂b

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 518 21) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 539 21) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 518 21 ++ slice donor 539 21 = slice donor 518 42 := rfl

private theorem target_layout :
    slice target 562 21 ++ slice target 583 21 = slice target 562 42 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 518 42) (slice target 562 42) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 518 42) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 518 42) (relabel names.symm s) t) :
    Trace M limits (slice target 562 42) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

namespace Output

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r106_value", "r112_value"),
   ("r106_z", "r112_z"),
   ("r107_value", "r113_value"),
   ("r107_z", "r113_z"),
   ("r108_value", "r114_value"),
   ("r108_z", "r114_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_14", "candidate_vadd_12"),
   ("candidate_vadd_15", "candidate_vadd_13"),
   ("candidate_vto_copy_61", "candidate_vto_copy_53")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vadd_15", "candidate_vneg", "candidate_vneg_1",
   "candidate_vto_copy_61", "out"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 560 10) (slice target 604 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 570 9) (slice target 614 9) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 560 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 570 9) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 560 10 ++ slice donor 570 9 = slice donor 560 19 := rfl

private theorem target_layout :
    slice target 604 10 ++ slice target 614 9 = slice target 604 19 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 560 19) (slice target 604 19) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 560 19) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 560 19) (relabel names.symm s) t) :
    Trace M limits (slice target 604 19) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Output

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientSource
