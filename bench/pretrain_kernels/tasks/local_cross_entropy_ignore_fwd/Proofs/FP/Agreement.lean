import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.OriginalExec
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

theorem agree_0 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "parameter1" i.val=b.mem "parameter1" i.val) (i : Fin span) :
    (originalStage0Exec rest span a).val.mem "vge" i.val =
      (candidateStage0Exec rest span b).val.mem "candidate_vge" i.val := by
  have rd0 : a.mem "parameter1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "parameter1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage0Exec,candidateStage0Exec]
  rw [dense_at span "vge" _ _ i.val i.isLt,
    dense_at span "candidate_vge" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_1 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vge" i.val=b.mem "candidate_vge" i.val)
    (m1 : ∀ i : Fin 256, a.mem "parameter0" i.val=b.mem "parameter0" i.val) (i : Fin span) :
    (originalStage1Exec rest span a).val.mem "vwhere" i.val =
      (candidateStage1Exec rest span b).val.mem "candidate_vwhere" i.val := by
  have rd0 : a.mem "vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  have rd1 : a.mem "parameter0" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "parameter0" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage1Exec,candidateStage1Exec]
  rw [dense_at span "vwhere" _ _ i.val i.isLt,
    dense_at span "candidate_vwhere" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0,rd1] <;> rfl

theorem agree_3 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 262144, a.mem "input0" i.val=b.mem "input0" i.val) (i : Fin span) :
    (originalStage3Exec rest span a).val.mem "vto_copy" i.val =
      (candidateStage2Exec rest span b).val.mem "candidate_vto_copy" i.val := by
  have rd0 : a.mem "input0" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = b.mem "input0" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) := by
    exact m0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage3Exec,candidateStage2Exec]
  rw [dense_at span "vto_copy" _ _ i.val i.isLt,
    dense_at span "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_4 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val) (i : Fin span) :
    (originalStage4Exec rest span a).val.mem "vmax_1_value" i.val =
      (candidateStage4Exec rest span b).val.mem "candidate_vmax_1_value" i.val := by
  have rd0 (j : TileIndex [span,1024]) : a.mem "vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) = b.mem "candidate_vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) := by
    exact m0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)),by
      have j0 := j.1.isLt
      have j1 := j.2.1.isLt
      omega⟩
  simp only [originalStage4Exec,candidateStage4Exec]
  rw [dense_at span "vmax_1_value" _ _ i.val i.isLt,
    dense_at span "candidate_vmax_1_value" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_6 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val) (i : Fin span) :
    (originalStage6Exec rest span a).val.mem "vsub" i.val =
      (candidateStage6Exec rest span b).val.mem "candidate_vsub" i.val := by
  have rd0 : a.mem "vto_copy" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = b.mem "candidate_vto_copy" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) := by
    exact m0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by
      have j0 := i.isLt
      omega⟩
  have rd1 : a.mem "vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = b.mem "candidate_vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) := by
    exact m1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage6Exec,candidateStage6Exec]
  rw [dense_at span "vsub" _ _ i.val i.isLt,
    dense_at span "candidate_vsub" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0,rd1] <;> rfl

theorem agree_7 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 262144, a.mem "vsub" i.val=b.mem "candidate_vsub" i.val) (i : Fin span) :
    (originalStage7Exec rest span a).val.mem "vexp" i.val =
      (candidateStage7Exec rest span b).val.mem "candidate_vexp" i.val := by
  have rd0 : a.mem "vsub" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = b.mem "candidate_vsub" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) := by
    exact m0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage7Exec,candidateStage7Exec]
  rw [dense_at span "vexp" _ _ i.val i.isLt,
    dense_at span "candidate_vexp" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_8 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 262144, a.mem "vexp" i.val=b.mem "candidate_vexp" i.val) (i : Fin span) :
    (originalStage8Exec rest span a).val.mem "vsum_1" i.val =
      (candidateStage8Exec rest span b).val.mem "candidate_vsum_1" i.val := by
  have rd0 (j : TileIndex [span,1024]) : a.mem "vexp" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val) = b.mem "candidate_vexp" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val) := by
    exact m0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val),by
      have j0 := j.1.isLt
      have j1 := j.2.1.isLt
      omega⟩
  simp only [originalStage8Exec,candidateStage8Exec]
  rw [dense_at span "vsum_1" _ _ i.val i.isLt,
    dense_at span "candidate_vsum_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_9 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vsum_1" i.val=b.mem "candidate_vsum_1" i.val) (i : Fin span) :
    (originalStage9Exec rest span a).val.mem "vlog" i.val =
      (candidateStage12Exec rest span b).val.mem "candidate_vlog" i.val := by
  have rd0 : a.mem "vsum_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vsum_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage9Exec,candidateStage12Exec]
  rw [dense_at span "vlog" _ _ i.val i.isLt,
    dense_at span "candidate_vlog" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_11 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vgather" i.val=b.mem "candidate_vgather" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val) (i : Fin span) :
    (originalStage11Exec rest span a).val.mem "vsub_1" i.val =
      (candidateStage11Exec rest span b).val.mem "candidate_vsub_1" i.val := by
  have rd0 : a.mem "vgather" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vgather" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  have rd1 : a.mem "vmax_1_value" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vmax_1_value" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage11Exec,candidateStage11Exec]
  rw [dense_at span "vsub_1" _ _ i.val i.isLt,
    dense_at span "candidate_vsub_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0,rd1] <;> rfl

theorem agree_12 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vsub_1" i.val=b.mem "candidate_vsub_1" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vlog" i.val=b.mem "candidate_vlog" i.val) (i : Fin span) :
    (originalStage12Exec rest span a).val.mem "vsub_2" i.val =
      (candidateStage13Exec rest span b).val.mem "candidate_vsub_2" i.val := by
  have rd0 : a.mem "vsub_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vsub_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  have rd1 : a.mem "vlog" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vlog" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage12Exec,candidateStage13Exec]
  rw [dense_at span "vsub_2" _ _ i.val i.isLt,
    dense_at span "candidate_vsub_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0,rd1] <;> rfl

theorem agree_13 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vsub_2" i.val=b.mem "candidate_vsub_2" i.val) (i : Fin span) :
    (originalStage13Exec rest span a).val.mem "vneg" i.val =
      (candidateStage14Exec rest span b).val.mem "candidate_vneg" i.val := by
  have rd0 : a.mem "vsub_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vsub_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage13Exec,candidateStage14Exec]
  rw [dense_at span "vneg" _ _ i.val i.isLt,
    dense_at span "candidate_vneg" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

theorem agree_14 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vge" i.val=b.mem "candidate_vne" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vneg" i.val=b.mem "candidate_vneg" i.val) (i : Fin span) :
    (originalStage14Exec rest span a).val.mem "vwhere_2" i.val =
      (candidateStage15Exec rest span b).val.mem "candidate_vwhere_2" i.val := by
  have rd0 : a.mem "vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vne" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  have rd1 : a.mem "vneg" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vneg" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage14Exec,candidateStage15Exec]
  rw [dense_at span "vwhere_2" _ _ i.val i.isLt,
    dense_at span "candidate_vwhere_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0,rd1] <;> rfl

theorem agree_15 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256)
    (a b : State Carrier)
    (m0 : ∀ i : Fin 256, a.mem "vwhere_2" i.val=b.mem "candidate_vwhere_2" i.val) (i : Fin span) :
    (originalStage15Exec rest span a).val.mem "out" i.val =
      (candidateStage16Exec rest span b).val.mem "out" i.val := by
  have rd0 : a.mem "vwhere_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = b.mem "candidate_vwhere_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) := by
    exact m0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by
      have j0 := i.isLt
      omega⟩
  simp only [originalStage15Exec,candidateStage16Exec]
  rw [dense_at span "out" _ _ i.val i.isLt,
    dense_at span "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,rd0] <;> rfl

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
