import bench.pretrain_kernels.tasks.local_fused_hc_pre_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def runOriginal23 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original23.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal23 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vmul_8") (out : 1≤b "vsum_4") :
    Safety.traceSafeList (model rest) b original23.surfaceBody s := by
  simp [original23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal23 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_4" ∨ 1 ≤ i) :
    (runOriginal23 rest s).val.mem r i=s.mem r i := by
  simp only [runOriginal23]
  exact State.scatter_frame (ι := TileIndex [1]) "vsum_4" (fun _ => 0) _ _ r i
    (outside.imp_right (fun hi _ _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hi))) _

#axiomsClean safeOriginal23
#axiomsClean frameOriginal23

def runCandidate23 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate23.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate23 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vmul_8") (out : 1≤b "candidate_vsum_4") :
    Safety.traceSafeList (model rest) b candidate23.surfaceBody s := by
  simp [candidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate23 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_4" ∨ 1 ≤ i) :
    (runCandidate23 rest s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact State.scatter_frame (ι := TileIndex [1]) "candidate_vsum_4" (fun _ => 0) _ _ r i
    (outside.imp_right (fun hi _ _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hi))) _

#axiomsClean safeCandidate23
#axiomsClean frameCandidate23

theorem values23 (rest : Algebra Word) (s t : State Word)
    (same0 : ∀ off, off<32768 → s.mem "vmul_8" off=t.mem "candidate_vmul_8" off)
    (j : Fin 1) :
    (runOriginal23 rest s).val.mem "vsum_4" j.val =
      (runCandidate23 rest t).val.mem "candidate_vsum_4" j.val := by
  have zero : j.val = 0 := by
    have := j.isLt
    omega
  have injective : Function.Injective (fun _ : TileIndex [1] => (0 : Nat)) :=
    fun ⟨i, ()⟩ ⟨k, ()⟩ _ => by
      congr
      exact Subsingleton.elim i k
  rw [zero]
  simp only [runOriginal23,runCandidate23]
  rw [State.scatter_readback (shape := [1]) "vsum_4" (fun _ => 0) _ _
        ((0 : Fin 1), ()) injective,
      State.scatter_readback (shape := [1]) "candidate_vsum_4" (fun _ => 0) _ _
        ((0 : Fin 1), ()) injective]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values23

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written23 : RegionPair := ⟨"vsum_4","candidate_vsum_4",1⟩

attribute [local irreducible] runOriginal23 runCandidate23 in
theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 32768 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 32768 ≤ limits "candidate_vmul_8") (cap_vsum_4 : 1 ≤ limits "vsum_4") (cap_candidate_vsum_4 : 1 ≤ limits "candidate_vsum_4") (same0 : ∀ off, off < 32768 → s.mem "vmul_8" off = t.mem "candidate_vmul_8" off) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody written23 s t a b := by
  have leftSafe := safeOriginal23 rest s limits cap_vmul_8 cap_vsum_4
  have rightSafe := safeCandidate23 rest t limits cap_candidate_vmul_8 cap_candidate_vsum_4
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal23 rest s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate23 rest t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_4" i=b.mem "candidate_vsum_4" i
    rw [ha,hb]
    exact values23 rest s t same0 (⟨i,inside⟩ : Fin 1)
  · intro r i outside
    rw [ha]
    exact frameOriginal23 rest s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate23 rest t r i outside

#axiomsClean pairedStage23
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
