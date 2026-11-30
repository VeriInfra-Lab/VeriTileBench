import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.FirstNorm
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.FirstClamp
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.Normalize

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizedValues

open VeriTile Triton FP.Structural
open ReductionModel (model)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

attribute [local irreducible] FirstNorm.Original.runOriginal FirstNorm.runCandidate
  FirstClamp.Original.runOriginal FirstClamp.runCandidate Normalize.Original.runOriginal Normalize.runCandidate

/-- The lane values of one individual matrix and its corresponding batch
slice agree after the source row norm, clamp, and transpose-normalization. -/
theorem normalized_slice_regions {α : Type} [Inhabited α] (M : Algebra α)
    (normStem clampStem divideStem : String) (inputBuffer normBuffer clampBuffer divideBuffer : RegionName)
    (inputNeNorm : inputBuffer ≠ normBuffer) (inputNeClamp : inputBuffer ≠ clampBuffer)
    (x xn xc xv y yn yc yv : State α)
    (oldNorm : xn = (FirstNorm.Original.runOriginal M normStem inputBuffer normBuffer x).val)
    (oldClamp : xc = (FirstClamp.Original.runOriginal (model M) clampStem normBuffer clampBuffer xn).val)
    (oldDivide : xv = (Normalize.Original.runOriginal (model M) divideStem inputBuffer clampBuffer divideBuffer 32768 xc).val)
    (newNorm : yn = (FirstNorm.runCandidate M 4 y).val)
    (newClamp : yc = (FirstClamp.runCandidate (model M) 4 yn).val)
    (newDivide : yv = (Normalize.runCandidate (model M) 131072 yc).val)
    (group : Fin 4) (given : ∀ i < 32768,
      x.mem inputBuffer i = y.mem "candidate_vlerp_1" (group.val * 32768 + i)) :
    ∀ i < 32768, xv.mem divideBuffer i = yv.mem "candidate_vdiv" (group.val * 32768 + i) := by
  have norm : xn.mem normBuffer 0 = yn.mem "candidate_vlinalg_vector_norm" group.val := calc
    _ = (FirstNorm.Original.runOriginal M normStem inputBuffer normBuffer x).val.mem normBuffer 0 :=
      congrArg (fun s : State α => s.mem normBuffer 0) oldNorm
    _ = (FirstNorm.runCandidate M 4 y).val.mem "candidate_vlinalg_vector_norm" group.val :=
      FirstNorm.row_norm_agrees_regions M normStem inputBuffer normBuffer 4 x y group given
    _ = _ := congrArg (fun s : State α => s.mem "candidate_vlinalg_vector_norm" group.val) newNorm.symm
  have clamp : xc.mem clampBuffer 0 = yc.mem "candidate_vclamp" group.val := calc
    _ = (FirstClamp.Original.runOriginal (model M) clampStem normBuffer clampBuffer xn).val.mem clampBuffer 0 :=
      congrArg (fun s : State α => s.mem clampBuffer 0) oldClamp
    _ = (FirstClamp.runCandidate (model M) 4 yn).val.mem "candidate_vclamp" group.val :=
      FirstClamp.row_clamp_agrees_regions (model M) clampStem normBuffer clampBuffer 4 xn yn group norm
    _ = _ := congrArg (fun s : State α => s.mem "candidate_vclamp" group.val) newClamp.symm
  have original_input (off : Nat) : xc.mem inputBuffer off = x.mem inputBuffer off := calc
    _ = (FirstClamp.Original.runOriginal (model M) clampStem normBuffer clampBuffer xn).val.mem inputBuffer off :=
      congrArg (fun s : State α => s.mem inputBuffer off) oldClamp
    _ = xn.mem inputBuffer off :=
      FirstClamp.Original.frameOriginal (model M) clampStem normBuffer clampBuffer xn inputBuffer off (Or.inl inputNeClamp)
    _ = (FirstNorm.Original.runOriginal M normStem inputBuffer normBuffer x).val.mem inputBuffer off :=
      congrArg (fun s : State α => s.mem inputBuffer off) oldNorm
    _ = _ := FirstNorm.Original.frameOriginal M normStem inputBuffer normBuffer x inputBuffer off (Or.inl inputNeNorm)
  have candidate_input (off : Nat) : yc.mem "candidate_vlerp_1" off = y.mem "candidate_vlerp_1" off := calc
    _ = (FirstClamp.runCandidate (model M) 4 yn).val.mem "candidate_vlerp_1" off :=
      congrArg (fun s : State α => s.mem "candidate_vlerp_1" off) newClamp
    _ = yn.mem "candidate_vlerp_1" off :=
      FirstClamp.frameCandidate (model M) 4 yn "candidate_vlerp_1" off (Or.inl (by decide))
    _ = (FirstNorm.runCandidate M 4 y).val.mem "candidate_vlerp_1" off :=
      congrArg (fun s : State α => s.mem "candidate_vlerp_1" off) newNorm
    _ = _ := FirstNorm.frameCandidate M 4 y "candidate_vlerp_1" off (Or.inl (by decide))
  have matched (off : Nat) (inside : off < 32768) :
      xc.mem inputBuffer off = yc.mem "candidate_vlerp_1" (group.val * 32768 + off) :=
    (original_input off).trans ((given off inside).trans (candidate_input _).symm)
  intro i inside
  have rightBound : group.val * 32768 + i < 131072 := by
    have := group.isLt
    omega
  calc
    _ = (Normalize.Original.runOriginal (model M) divideStem inputBuffer clampBuffer divideBuffer 32768 xc).val.mem divideBuffer i :=
      congrArg (fun s : State α => s.mem divideBuffer i) oldDivide
    _ = (Normalize.runCandidate (model M) 131072 yc).val.mem "candidate_vdiv" (group.val * 32768 + i) :=
      Normalize.slice_agrees_regions (model M) divideStem inputBuffer clampBuffer divideBuffer xc yc 32768 131072 i group inside inside rightBound matched clamp
    _ = _ := congrArg (fun s : State α => s.mem "candidate_vdiv" (group.val * 32768 + i)) newDivide.symm

#axiomsClean normalized_slice_regions

abbrev normalized_slice {α : Type} [Inhabited α] (M : Algebra α) :=
  normalized_slice_regions M "r3" "r4" "r5" "vlerp_1" "vlinalg_vector_norm" "vclamp" "vdiv"
    (by decide) (by decide)

#axiomsClean normalized_slice

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizedValues
