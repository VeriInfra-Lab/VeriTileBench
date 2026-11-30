import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortCode
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortIteration

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
open VeriTile.Triton.FP.StableTopKScratch (Trace readIndex)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def prepareRank (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α) :
    {t : State α // run M (rankSetupCode stem d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [rankSetupCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem prepare_rank_ready (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (load : ∀ x, M.fp32Load x = x)
    (values : Clean α) (h : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=values i) :
    RankReady (rankRegisters stem) d (prepareRank stem M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [prepareRank,rankRegisters,State.setReg,reg_eq_iff]
  · simp [prepareRank,rankRegisters,State.setReg,reg_eq_iff]
  · simp only [prepareRank,rankRegisters]
    simp [State.setReg,reg_eq_iff,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,load]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [prepareRank,rankRegisters,State.setReg,reg_eq_iff]

theorem prepare_rank_safe (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (b : RegionName→Nat) (bound : 512≤b d.clean) :
    Safety.traceSafeList M b (rankSetupCode stem d) s := by
  simp [rankSetupCode,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def advanceRankState (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady (rankRegisters stem) d s values ranks) :
    {t : State α // run (rankModel rest eq lt) (rankStepCode stem d)
      (s.setReg (rankRegisters stem).other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [rankRegisters] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [rankStepCode,rankRegisters,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,reg_eq_iff,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem advance_rank_ready (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady (rankRegisters stem) d s values ranks) :
    RankReady (rankRegisters stem) d (advanceRankState stem rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [rankRegisters] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [advanceRankState,rankRegisters,State.setReg,reg_eq_iff,hz,hl,hr,hRank]
  · simp [advanceRankState,rankRegisters,State.setReg,reg_eq_iff,hz,hl,hr,hRank]
  · simp [advanceRankState,rankRegisters,State.setReg,reg_eq_iff,hz,hl,hr,hRank]
  · simp [advanceRankState,rankRegisters,State.setReg,reg_eq_iff,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 16 32 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,rankModel_load,natLt,numeric]

theorem advance_rank_safe (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady (rankRegisters stem) d s values ranks) (b : RegionName→Nat) (bound : 512≤b d.clean) :
    Safety.traceSafeList (rankModel rest eq lt) b (rankStepCode stem d)
      (s.setReg (rankRegisters stem).other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [rankRegisters] at hz hl hr hRank
  simp [rankStepCode,rankRegisters,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem advance_rank_memory (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady (rankRegisters stem) d s values ranks) :
    (advanceRankState stem rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean prepare_rank_ready
#axiomsClean prepare_rank_safe
#axiomsClean advance_rank_ready
#axiomsClean advance_rank_safe

theorem executeRank (stem : String) {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Regions) (s : State α)
    (b : RegionName→Nat) (bound : 512≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (rankModel rest eq lt) b (rankSetupCode stem d ++ [rankLoop stem d]) s t ∧
      RankReady (rankRegisters stem) d t vals (computeRank eq lt vals 16) ∧ t.mem=s.mem := by
  let M := rankModel rest eq lt
  let setup := prepareRank stem M d s
  have ready : RankReady (rankRegisters stem) d setup.val vals (computeRank eq lt vals 0) :=
    prepare_rank_ready stem M d s (rankModel_load rest eq lt) vals read
  have next (cur : Nat) (z : State α) (_ : cur<16)
      (ok : RankReady (rankRegisters stem) d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (rankStepCode stem d) (z.setReg (rankRegisters stem).other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (rankStepCode stem d) (z.setReg (rankRegisters stem).other .nat [] (fun _=>cur)) ∧
        RankReady (rankRegisters stem) d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := advanceRankState stem rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,advance_rank_safe stem rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact advance_rank_ready stem rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d (rankRegisters stem) (rankStepCode stem d)
    vals 16 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,prepare_rank_safe stem M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩


#axiomsClean executeRank

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution
