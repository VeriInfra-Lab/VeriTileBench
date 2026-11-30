import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Store
import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Values

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (Axes Bounds Dispatch DispatchReady SampleMemory SharedReady
  Routed p32 xValues preserve_sample read_word append_run append_safe dot16_available)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def expectedBefore (slot : Nat) : FP.Value .bf16 := if slot=0 then zero16 else candidateWord

private theorem plus_delta (slot : Nat) :
    FP.add .ieeeValue (expectedBefore slot) (if slot=0 then candidateWord else zero16)=candidateWord := by
  by_cases first : slot=0 <;> simp only [expectedBefore,first,if_true,if_false] <;> decide +kernel

theorem update_word (rest : Algebra Carrier) (s : State Carrier)
    (sample : SampleMemory s.mem) (token slot : Nat) (w : Probability s token slot)
    (old : s.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedBefore slot))) :
    let d := downState (profile rest) (dot16 (extra rest)) s token slot
    let delta := inputDelta (profile rest) (dot16 (extra rest)) s token slot
    storeValues (profile rest) d token delta (0,0,PUnit.unit)=value16 candidateWord := by
  have idc (a : Carrier) : (profile rest).cast none .bf16 .bf16 a=a := rfl
  have add (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  have same : (downState (profile rest) (dot16 (extra rest)) s token slot).mem=s.mem := rfl
  have off : token*2048+(0:Fin 2048).val=token*2048 := by rw [show (0:Fin 2048).val=0 by rfl,Nat.add_zero]
  dsimp only
  simp only [storeValues,combineTiles,previousTile,MoETopKRenorm.expertOffset,same,off,old,read_word,
    delta_word rest s sample token slot w,idc,add,plus_delta]

theorem preserve_x (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    (stored M (downState M dot s token slot) token (inputDelta M dot s token slot)).regs .bf16 [16,2048] "x"=
      s.regs .bf16 [16,2048] "x" := by
  simp [stored,writeRow,registersForStore,downState,projectDownState,activated,projected,expertPointwiseState,
    expertDotsState,projectedInputs,picked,State.setReg,State.scatter_regs]

theorem preserve_token (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat)
    (old : s.regs .nat [] "token"=some (fun _=>token)) :
    (stored M (downState M dot s token slot) token (inputDelta M dot s token slot)).regs .nat [] "token"=
      some (fun _=>token) := by
  simp [stored,writeRow,registersForStore,down_token M dot s token slot old,State.setReg,State.scatter_regs]

attribute [local irreducible] stored writeRow in
theorem expert_step (rest : Algebra Carrier) (b : RegionName → Nat) (valid : Bounds b)
    (token slot : Nat) (tokenInside : token<16) (slotInside : slot<6) (s : State Carrier)
    (ready : DispatchReady Bool.false s) (tokenReg : s.regs .nat [] "token"=some (fun _=>token))
    (old : s.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedBefore slot))) :
    ∃ t, run (profile rest) slots (s.setReg "slot" .nat [] (fun _=>slot))=some t ∧
      Safety.traceSafeList (profile rest) b slots (s.setReg "slot" .nat [] (fun _=>slot)) ∧
      DispatchReady Bool.false t ∧ t.regs .nat [] "token"=some (fun _=>token) ∧
      t.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedBefore (slot+1))) ∧
      ∀ (r : RegionName) i, (r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) → t.mem r i=s.mem r i := by
  let M := profile rest
  let dot : Generic.DotOracle := dot16 (extra rest)
  let good := dot16_available (extra rest)
  let input : Dispatch s token slot :=
    ⟨tokenReg,ready.shared.axes,ready.routed.index ⟨token,tokenInside⟩ slot slotInside⟩
  let first := picked M s token slot
  let mid := projectedInputs first slot
  let active := activated M dot s token slot
  let down := downState M dot s token slot
  let delta := inputDelta M dot s token slot
  let last := stored M down token delta
  have axes1 := picked_axes M s token slot input
  have axes4 := down_axes M dot s token slot ready.shared.axes
  have expert : first.regs .nat [] "expert"=some (fun _=>slot) := rfl
  have same : down.mem=s.mem := rfl
  have frame (r : RegionName) (i : Nat) (outside : r≠"out" ∨ ∀ c : Fin 2048, i≠token*2048+c.val) :
      last.mem r i=s.mem r i :=
    (row_frame M down token delta r i outside).trans (congrFun (congrFun same r) i)
  have w : Probability s token slot := ready.probability ⟨token,tokenInside⟩ ⟨slot,slotInside⟩
  have word := row_result M down token delta (0:Fin 2048)
  simp only [show (0:Fin 2048).val=0 by rfl,Nat.add_zero] at word
  have result := word.trans (congrArg (Cell.mk .bf16) (update_word rest s ready.sample token slot w old))
  have sameInput : xValues last.mem=xValues s.mem := by
    funext i
    exact congrArg (Cell.read .bf16) (frame "x" (i.1.val*2048+i.2.1.val) (Or.inl (by decide)))
  have x : last.regs .bf16 [16,2048] "x"=some (xValues last.mem) :=
    (preserve_x M dot s token slot).trans (ready.shared.input.trans (congrArg some sameInput.symm))
  have surviving : DispatchReady Bool.false last := by
    constructor
    · exact ⟨row_regs M down token delta axes4,x⟩
    · exact preserve_sample s.mem last.mem ready.sample (fun r i out _ _ _=>frame r i (Or.inl out))
    · constructor
      · intro i j le
        exact (frame "route_index" _ (Or.inl (by decide))).trans (ready.routed.index i j le)
      · intro i j le
        exact (frame "route_score" _ (Or.inl (by decide))).trans (ready.routed.score i j le)
    · intro i j
      exact (frame "route_prob" _ (Or.inl (by decide))).trans (ready.probability i j)
  refine ⟨last,?_,?_,surviving,preserve_token M dot s token slot tokenReg,?_,frame⟩
  · rw [slots_code]
    exact append_run _ _ _ _ _ _ (pick_run M s token slot input)
      (append_run _ _ _ _ _ _ (weights_run M first slot axes1 expert)
        (append_run _ _ _ _ _ _ (run_activation M dot good s token slot)
          (append_run _ _ _ _ _ _ (run_down M dot good s token slot ready.shared.axes)
            (row_run M down token delta axes4.hidden (down_token M dot s token slot tokenReg) (down_delta M dot s token slot)))))
  · rw [slots_code]
    refine append_safe _ _ _ _ _ _ (pick_run M s token slot input)
      (pick_safe M s token slot input tokenInside slotInside b valid.index valid.probability valid.token) ?_
    refine append_safe _ _ _ _ _ _ (weights_run M first slot axes1 expert)
      (weights_safe M first slot slotInside axes1 expert b valid.gate valid.up) ?_
    refine append_safe _ _ _ _ _ _ (run_activation M dot good s token slot) (activation_safe M b mid) ?_
    exact append_safe _ _ _ _ _ _ (run_down M dot good s token slot ready.shared.axes)
      (down_safe M dot good b s token slot slotInside valid.down ready.shared.axes)
      (row_safe M down token tokenInside b valid.output delta axes4.hidden (down_token M dot s token slot tokenReg)
        (down_delta M dot s token slot))
  · have nonzero : slot+1≠0 := Nat.succ_ne_zero slot
    simpa only [expectedBefore,nonzero,if_false] using result

#axiomsClean expert_step
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput
