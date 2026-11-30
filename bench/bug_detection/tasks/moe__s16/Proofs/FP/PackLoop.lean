import bench.bug_detection.tasks.moe__s16.Proofs.FP.Token
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem pack_loop (M : Algebra Carrier) (tokens expert nextIndex : Nat) (b : RegionName→Nat)
    (inside : nextIndex≤tokens) (hi : tokens*6≤b "route_index") (hp : tokens*6≤b "route_prob")
    (ht : tokens≤b "packed_token") (hw : tokens≤b "packed_weight") (s : State Carrier)
    (current : s.regs .nat [] "expert"=some (fun _=>expert))
    (count : s.regs .nat [] "count"=some (fun _=>packAmount expert nextIndex)) (word : Carrier)
    (routes : RouteCells tokens word s.mem)
    (prefixCells : PackedCells (packAmount expert nextIndex) (M.fp32Load word) s.mem) :
    ∃ t, range M "token" nextIndex tokens 1 (tokenCode tokens) s=some t ∧
      Safety.rangeSafe M b "token" nextIndex tokens 1 (tokenCode tokens) s ∧
      t.regs .nat [] "count"=some (fun _=>packAmount expert tokens) ∧
      PackedCells (packAmount expert tokens) (M.fp32Load word) t.mem ∧
      (∀ (r : RegionName) i, r≠"packed_token" → r≠"packed_weight" → t.mem r i=s.mem r i) ∧
      (∀ d shape (n : RegName), n≠"token" → n≠"count" → n∉slotRegisters → t.regs d shape n=s.regs d shape n) := by
  by_cases keep : nextIndex<tokens
  · obtain ⟨after,taken,nextCount,nextCells,mem,regs⟩ :=
      token_run M tokens expert nextIndex b keep hi hp ht hw s current count word routes prefixCells
    have nextExpert : after.regs .nat [] "expert"=some (fun _=>expert) := by
      rw [regs .nat [] "expert" (by decide) (by decide) (by decide)]
      exact current
    have nextRoutes : RouteCells tokens word after.mem := by
      constructor
      · intro row bound slot valid
        rw [mem "route_index" _ (by decide) (by decide)]
        exact routes.index row bound slot valid
      · intro row bound slot valid
        rw [mem "route_prob" _ (by decide) (by decide)]
        exact routes.weight row bound slot valid
    obtain ⟨t,ran,safe,finalCount,finalCells,tailMem,tailRegs⟩ := pack_loop M tokens expert (nextIndex+1) b
      (by omega) hi hp ht hw after nextExpert nextCount word nextRoutes nextCells
    refine ⟨t,?_,?_,finalCount,finalCells,?_,?_⟩
    · rw [range.eq_1]
      simp only [Nat.one_ne_zero,if_false,keep,if_true,taken.ran,bind,Option.bind,ran]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,keep,if_true,taken.ran]
      exact ⟨taken.safe,safe⟩
    · intro r i unchangedT unchangedW
      exact (tailMem r i unchangedT unchangedW).trans (mem r i unchangedT unchangedW)
    · intro d shape n unchangedT unchangedC unchangedS
      exact (tailRegs d shape n unchangedT unchangedC unchangedS).trans (regs d shape n unchangedT unchangedC unchangedS)
  · have done : nextIndex=tokens := by omega
    subst nextIndex
    exact ⟨s,by rw [range.eq_1]; simp,by rw [Safety.rangeSafe.eq_1]; simp,count,prefixCells,
      fun _ _ _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩
termination_by tokens-nextIndex
decreasing_by omega

theorem pack_trace (M : Algebra Carrier) (tokens expert : Nat) (b : RegionName→Nat)
    (hi : tokens*6≤b "route_index") (hp : tokens*6≤b "route_prob")
    (ht : tokens≤b "packed_token") (hw : tokens≤b "packed_weight") (s : State Carrier)
    (current : s.regs .nat [] "expert"=some (fun _=>expert)) (axes : Axes tokens s)
    (word : Carrier) (routes : RouteCells tokens word s.mem) :
    ∃ t, Trace M b (packCode tokens) s t ∧
      t.regs .nat [] "count"=some (fun _=>packAmount expert tokens) ∧
      PackedCells (packAmount expert tokens) (M.fp32Load word) t.mem ∧
      t.regs .nat [] "expert"=some (fun _=>expert) ∧ Axes tokens t ∧
      t.regs .bf16 [tokens,2048] "x"=s.regs .bf16 [tokens,2048] "x" ∧
      (∀ (r : RegionName) i, r≠"packed_token" → r≠"packed_weight" → t.mem r i=s.mem r i) := by
  let start := resetCount s
  have ran : Trace M b (packInit tokens) s start := ⟨initial_count M tokens s,initial_safe M tokens b s⟩
  have expertStart : start.regs .nat [] "expert"=some (fun _=>expert) := by simpa [start,resetCount,State.setReg] using current
  have countStart : start.regs .nat [] "count"=some (fun _=>packAmount expert 0) := by
    simp [start,resetCount,packAmount,State.setReg]
  have empty : PackedCells (packAmount expert 0) (M.fp32Load word) start.mem := by
    simpa [packAmount] using packed_empty (M.fp32Load word) start.mem
  obtain ⟨done,selected,safe,count,cells,memory,regs⟩ := pack_loop M tokens expert 0 b (Nat.zero_le _)
    hi hp ht hw start expertStart countStart word routes empty
  refine ⟨done,?_,count,cells,?_,?_,?_,memory⟩
  · rw [pack_parts]
    exact ran.concat (Trace.rangeStmt selected safe)
  · rw [regs .nat [] "expert" (by decide) (by decide) (by decide)]
    exact expertStart
  · constructor
    · rw [regs .nat [tokens] "t" (by decide) (by decide) (by decide)]
      simpa [start,resetCount,State.setReg] using axes.tokensAxis
    · rw [regs .nat [2048] "h" (by decide) (by decide) (by decide)]
      simpa [start,resetCount,State.setReg] using axes.hidden
    · rw [regs .nat [128] "e" (by decide) (by decide) (by decide)]
      simpa [start,resetCount,State.setReg] using axes.experts
    · rw [regs .nat [6] "j" (by decide) (by decide) (by decide)]
      simpa [start,resetCount,State.setReg] using axes.slots
    · rw [regs .nat [640] "k" (by decide) (by decide) (by decide)]
      simpa [start,resetCount,State.setReg] using axes.intermediate
  · rw [regs .bf16 [tokens,2048] "x" (by decide) (by decide) (by decide)]
    simp [start,resetCount,State.setReg]

#axiomsClean pack_loop
#axiomsClean pack_trace
end
end VeriTile.Triton.FP.MoEPacked
