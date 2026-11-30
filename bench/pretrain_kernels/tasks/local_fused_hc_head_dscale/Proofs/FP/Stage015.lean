import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
private theorem one_index : TileShape.allIndices [1] = [(0, PUnit.unit)] := by rfl

attribute [local irreducible] List.finRange TileShape.allIndices

def runOriginal15 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original15.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal15 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vmul_4") (out : 1≤b "vsum_3") :
    Safety.traceSafeList (model rest) b original15.surfaceBody s := by
  simp [original15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact Nat.zero_lt_of_lt out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal15 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_3" ∨ 1 ≤ i) :
    (runOriginal15 rest s).val.mem r i=s.mem r i := by
  simp only [runOriginal15, one_index, List.foldl_cons, List.foldl_nil]
  exact State.write_other _ "vsum_3" r 0 i _ (outside.imp id (by omega))

#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def runCandidate15 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate15.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate15 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vmul_4") (out : 1≤b "candidate_vsum_3") :
    Safety.traceSafeList (model rest) b candidate15.surfaceBody s := by
  simp [candidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact Nat.zero_lt_of_lt out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate15 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_3" ∨ 1 ≤ i) :
    (runCandidate15 rest s).val.mem r i=s.mem r i := by
  simp only [runCandidate15, one_index, List.foldl_cons, List.foldl_nil]
  exact State.write_other _ "candidate_vsum_3" r 0 i _ (outside.imp id (by omega))

#axiomsClean safeCandidate15
#axiomsClean frameCandidate15

theorem values15 (rest : Algebra Word) (s t : State Word)
    (same0 : ∀ off, off<32768 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off)
    (j : Fin 1) :
    (runOriginal15 rest s).val.mem "vsum_3" j.val =
      (runCandidate15 rest t).val.mem "candidate_vsum_3" j.val := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [runOriginal15, runCandidate15, one_index, List.foldl_cons, List.foldl_nil,
    Fin.val_zero, State.write_same]
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values15

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written15 : RegionPair := ⟨"vsum_3","candidate_vsum_3",1⟩

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_4 : 32768 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 32768 ≤ limits "candidate_vmul_4") (cap_vsum_3 : 1 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 1 ≤ limits "candidate_vsum_3") (same0 : ∀ off, off < 32768 → s.mem "vmul_4" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody
      written15 s t a b := by
  have leftSafe := safeOriginal15 rest s limits cap_vmul_4 cap_vsum_3
  have rightSafe := safeCandidate15 rest t limits cap_candidate_vmul_4 cap_candidate_vsum_3
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal15 rest s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate15 rest t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_3" i=b.mem "candidate_vsum_3" i
    rw [ha,hb]
    exact values15 rest s t same0 (⟨i,inside⟩ : Fin 1)
  · intro r i outside
    rw [ha]
    exact frameOriginal15 rest s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate15 rest t r i outside


#axiomsClean pairedStage15
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
