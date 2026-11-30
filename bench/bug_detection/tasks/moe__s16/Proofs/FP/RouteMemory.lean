import bench.bug_detection.tasks.moe__s16.Proofs.FP.RouteExecution
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile half32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5700000
set_option linter.unusedSimpArgs false

def stripeOffset {tokens : Nat} (slot : Nat) (i : TileIndex [tokens]) : Nat := i.1.val*6+slot

def routeScatter (tokens : Nat) (s : State Carrier) (slot : Nat) (region : RegionName) (v : Cell Carrier) : State Carrier :=
  (TileShape.allIndices [tokens]).foldl (fun t j=>t.write region (stripeOffset slot j) v) s

theorem route_writes (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) :
    (routeStep tokens rest slot inside s ready).val.mem=
      (routeScatter tokens (routeScatter tokens s slot "route_index" (Cell.mk .nat slot)) slot "route_score"
        (Cell.mk .real (value32 half32))).mem := by
  simp only [routeStep,routeScatter,stripeOffset,FP.SiluExpansion.scatter_memory,State.setReg,State.scatter_regs,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,id_eq]

theorem stripe_injective (tokens : Nat) (slot : Nat) : Function.Injective (@stripeOffset tokens slot) := by
  intro a b h
  have eq : a.1.val=b.1.val := by unfold stripeOffset at h; omega
  exact Prod.ext (Fin.ext eq) (Subsingleton.elim _ _)

theorem stripe_write (tokens : Nat) (s : State Carrier) (slot : Nat) (r : RegionName) (value : Cell Carrier) (row : Fin tokens) :
    (routeScatter tokens s slot r value).mem r (row.val*6+slot)=value :=
  State.scatter_readback r (stripeOffset slot) (fun _=>value) s (row,PUnit.unit) (stripe_injective tokens slot)

theorem stripe_frame (tokens : Nat) (s : State Carrier) (slot : Nat) (region : RegionName) (value : Cell Carrier)
    (r : RegionName) (index : Nat)
    (outside : r≠region ∨ ∀ i : TileIndex [tokens], index≠stripeOffset slot i) :
    (routeScatter tokens s slot region value).mem r index=s.mem r index :=
  State.scatter_frame region (stripeOffset slot) (fun _=>value) _ r index
    (outside.imp_right fun h j _=>h j) s

theorem route_index_written (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) (row : Fin tokens) :
    (routeStep tokens rest slot inside s ready).val.mem "route_index" (row.val*6+slot)=Cell.mk .nat slot := by
  rw [route_writes,stripe_frame tokens _ _ "route_score" _ _ _ (Or.inl (by decide))]
  exact stripe_write tokens s slot "route_index" _ row

theorem route_score_written (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) (row : Fin tokens) :
    (routeStep tokens rest slot inside s ready).val.mem "route_score" (row.val*6+slot)=Cell.mk .real (value32 half32) := by
  rw [route_writes]
  exact stripe_write tokens _ slot "route_score" _ row

theorem route_frame (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) (r : RegionName) (i : Nat)
    (unchanged : (r≠"route_index" ∧ r≠"route_score") ∨ ∀ j : TileIndex [tokens], i≠stripeOffset slot j) :
    (routeStep tokens rest slot inside s ready).val.mem r i=s.mem r i := by
  rw [route_writes]
  rcases unchanged with ⟨hi,hs⟩|offset
  · rw [stripe_frame tokens _ _ _ _ _ _ (Or.inl hs),stripe_frame tokens _ _ _ _ _ _ (Or.inl hi)]
  · rw [stripe_frame tokens _ _ _ _ _ _ (Or.inr offset),stripe_frame tokens _ _ _ _ _ _ (Or.inr offset)]

theorem route_registers (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) :
    RoutingRegisters tokens (routeStep tokens rest slot inside s ready).val (remainingWords tokens (slot+1)) := by
  constructor
  · constructor <;> simp [routeStep,State.setReg,State.scatter_regs,
      ready.axes.tokensAxis,ready.axes.hidden,ready.axes.experts,ready.axes.slots,ready.axes.intermediate]
  · have same : xValues tokens (routeStep tokens rest slot inside s ready).val.mem=xValues tokens s.mem := by
      funext i
      exact congrArg (Cell.read .bf16) (route_frame tokens rest slot inside s ready "x"
        (i.1.val*2048+i.2.1.val) (Or.inl ⟨by decide,by decide⟩))
    have old : (routeStep tokens rest slot inside s ready).val.regs .bf16 [tokens,2048] "x"=s.regs .bf16 [tokens,2048] "x" := by
      simp [routeStep,State.setReg,State.scatter_regs]
    exact old.trans (ready.x.trans (congrArg some same.symm))
  · simp [routeStep,State.setReg,State.scatter_regs]
    funext i
    rcases i with ⟨row,col,tail⟩
    cases tail
    have minus : (profile rest).negInf=value32 inf32 := rfl
    have equal := congrArg value32 (remove_selected slot col)
    simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,remainingWords,minus,numericEq]
    by_cases now : col.val=slot <;> simpa only [now,decide_true,decide_false,if_true,if_false] using equal

structure Routed (tokens : Nat) (mem : RegionName → Nat → Cell Carrier) (slots : Nat) : Prop where
  index : ∀ (i : Fin tokens) j, j<slots → mem "route_index" (i.val*6+j)=Cell.mk .nat j
  score : ∀ (i : Fin tokens) j, j<slots → mem "route_score" (i.val*6+j)=Cell.mk .real (value32 half32)

theorem route_preserved (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) (old : Routed tokens s.mem slot) :
    Routed tokens (routeStep tokens rest slot inside s ready).val.mem (slot+1) := by
  have different (i : Fin tokens) (j : Nat) (earlier : j<slot) (p : TileIndex [tokens]) :
      i.val*6+j≠stripeOffset slot p := by unfold stripeOffset; omega
  constructor
  · intro i j processed
    by_cases now : j=slot
    · subst j
      exact route_index_written tokens rest slot inside s ready i
    · have earlier : j<slot := by omega
      rw [route_frame tokens rest slot inside s ready "route_index" _ (Or.inr (different i j earlier))]
      exact old.index i j earlier
  · intro i j processed
    by_cases now : j=slot
    · subst j
      exact route_score_written tokens rest slot inside s ready i
    · have earlier : j<slot := by omega
      rw [route_frame tokens rest slot inside s ready "route_score" _ (Or.inr (different i j earlier))]
      exact old.score i j earlier

#axiomsClean route_writes
#axiomsClean route_preserved
end
end VeriTile.Triton.FP.MoEPacked
