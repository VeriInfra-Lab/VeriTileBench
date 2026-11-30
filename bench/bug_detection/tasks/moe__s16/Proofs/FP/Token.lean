import bench.bug_detection.tasks.moe__s16.Proofs.FP.PackStore
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 7800000

def packAmount (expert accumulated : Nat) :=
  if expert<6 then accumulated else 0

structure RouteCells (tokens : Nat) (word : Carrier) (mem : RegionName→Nat→Cell Carrier) : Prop where
  index : ∀ token<tokens, ∀ slot<6, mem "route_index" (token*6+slot)=Cell.mk .nat slot
  weight : ∀ token<tokens, ∀ slot<6, mem "route_prob" (token*6+slot)=Cell.mk .real word

structure PackedCells (size : Nat) (word : Carrier) (mem : RegionName→Nat→Cell Carrier) : Prop where
  index : ∀ i<size, mem "packed_token" i=Cell.mk .nat i
  weight : ∀ i<size, mem "packed_weight" i=Cell.mk .real word

theorem packed_empty (word : Carrier) (mem : RegionName→Nat→Cell Carrier) : PackedCells 0 word mem := by
  constructor <;> intro i impossible <;> omega

private theorem append_slots (s : State Carrier) (expert token : Nat)
    (zero word : Carrier) (M : Algebra Carrier)
    (old : PackedCells (packAmount expert token) (M.fp32Load word) s.mem) :
    PackedCells (packAmount expert (token+1)) (M.fp32Load word)
      (appendPacked s (packAmount expert token) token (decide (expert<6))
        (weightThrough M zero word expert 6)).mem := by
  by_cases active : expert<6
  · simp only [packAmount,if_pos active,decide_true,appendPacked,if_true,weightThrough,State.setReg_mem,State.write]
    constructor
    · intro i within
      by_cases last : i=token
      · subst i
        simp [active]
      · simp [active,last,Ne.symm last]
        exact old.index i (by unfold packAmount; simp [active]; omega)
    · intro i within
      by_cases last : i=token
      · subst i
        simp [active]
      · simp [active,last,Ne.symm last]
        exact old.weight i (by unfold packAmount; simp [active]; omega)
  · simpa [packAmount,active,appendPacked] using old

private theorem append_count (s : State Carrier) (expert token : Nat) (weight : Carrier)
    (holds : s.regs .nat [] "count"=some (fun _=>packAmount expert token)) :
    (appendPacked s (packAmount expert token) token (decide (expert<6)) weight).regs .nat [] "count" =
      some (fun _=>packAmount expert (token+1)) := by
  by_cases active : expert<6
  · simp [appendPacked,packAmount,active]
  · simpa [appendPacked,packAmount,active] using holds

theorem token_run (M : Algebra Carrier) (tokens expert token : Nat) (b : RegionName→Nat)
    (tokenFits : token<tokens) (hi : tokens*6≤b "route_index") (hp : tokens*6≤b "route_prob")
    (ht : tokens≤b "packed_token") (hw : tokens≤b "packed_weight") (s : State Carrier)
    (current : s.regs .nat [] "expert"=some (fun _=>expert))
    (count : s.regs .nat [] "count"=some (fun _=>packAmount expert token)) (word : Carrier)
    (source : RouteCells tokens word s.mem) (packed : PackedCells (packAmount expert token) (M.fp32Load word) s.mem) :
    ∃ t, Trace M b (tokenCode tokens) (s.setReg "token" .nat [] (fun _=>token)) t ∧
      t.regs .nat [] "count"=some (fun _=>packAmount expert (token+1)) ∧
      PackedCells (packAmount expert (token+1)) (M.fp32Load word) t.mem ∧
      (∀ (r : RegionName) i, r≠"packed_token" → r≠"packed_weight" → t.mem r i=s.mem r i) ∧
      (∀ d shape n, n≠"token" → n≠"count" → n∉slotRegisters → t.regs d shape n=s.regs d shape n) := by
  let fed := s.setReg "token" .nat [] (fun _=>token)
  let init := resetSelect M fed
  have first : Trace M b (tokenInit tokens) fed init := ⟨initial_select M tokens fed,select_safe M tokens b fed⟩
  have ready : SelectRegisters token expert (decide (expert<0)) (weightThrough M (emptyWeight M) word expert 0) init := by
    constructor <;> simp [init,fed,resetSelect,weightThrough,State.setReg,current]
  obtain ⟨middle,ran,safe,selected,mem,frame⟩ := scan_slots M tokens token expert 0 (emptyWeight M) word init
    (by decide) ready (fun j inside=>source.index token tokenFits j inside) (fun j inside=>source.weight token tokenFits j inside)
    b tokenFits hi hp
  have countMiddle : middle.regs .nat [] "count"=some (fun _=>packAmount expert token) := by
    rw [frame .nat [] "count" (by decide)]
    simpa [init,fed,resetSelect,State.setReg] using count
  let result := appendPacked middle (packAmount expert token) token (decide (expert<6))
    (weightThrough M (emptyWeight M) word expert 6)
  have safeCount (n : Nat) (bound : tokens≤n) (on : decide (expert<6)=Bool.true) :
      packAmount expert token<n := by
    have active : expert<6 := of_decide_eq_true on
    simp only [packAmount,if_pos active]
    omega
  have store : Trace M b (packWrite tokens) middle result :=
    ⟨run_append_packed M tokens token expert _ _ _ middle selected countMiddle,
      append_packed_safe M tokens token expert _ _ _ middle selected countMiddle b
        (safeCount _ ht) (safeCount _ hw)⟩
  have previous : PackedCells (packAmount expert token) (M.fp32Load word) middle.mem := by
    rw [mem]
    exact packed
  refine ⟨result,?_,append_count middle expert token _ countMiddle,append_slots middle expert token _ word M previous,?_,?_⟩
  · rw [token_parts]
    exact first.concat ((Trace.rangeStmt ran safe).concat store)
  · intro r i awayT awayW
    have unchanged : result.mem r i=middle.mem r i := by
      by_cases active : expert<6 <;> simp [result,appendPacked,active,State.write,awayT,awayW]
    exact unchanged.trans (congrFun (congrFun mem r) i)
  · intro d shape n notToken notCount notSlot
    have unrelated (name : RegName) (present : name∈slotRegisters) : n≠name := by
      intro eq
      exact notSlot (eq.symm ▸ present)
    have middleFrame : middle.regs d shape n=s.regs d shape n := by
      rw [frame d shape n notSlot]
      simp [init,fed,resetSelect,State.setReg,notToken,unrelated "active" (by decide),unrelated "weight" (by decide)]
    by_cases active : expert<6 <;> simpa [result,appendPacked,active,State.setReg,State.write,notCount] using middleFrame

#axiomsClean token_run
end
end VeriTile.Triton.FP.MoEPacked
