import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Step

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (Bounds DispatchReady token_dispatch cleared)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def holdsWord (mem : RegionName → Nat → Cell Carrier) (token : Nat) : Prop :=
  mem "out" (token*2048)=Cell.mk .bf16 (value16 candidateWord)

private theorem cleared_first (mem : RegionName → Nat → Cell Carrier) (row : Fin 16)
    (h : cleared mem row) : mem "out" (row.val * 2048) = Cell.mk .bf16 (value16 zero16) := by
  let first : Fin 2048 := ⟨0, by decide⟩
  exact (congrArg (mem "out") (Nat.add_zero (row.val * 2048))).symm.trans (h first)

theorem slot_loop (rest : Algebra Carrier) (bounds : RegionName → Nat) (valid : Bounds bounds)
    (token slot : Nat) (tokenInside : token<16) (limit : slot≤6)
    (s : State Carrier) (ready : DispatchReady Bool.false s) (tokenReg : s.regs .nat [] "token"=some (fun _=>token))
    (previous : s.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedBefore slot))) :
    ∃ t, range (profile rest) "slot" slot 6 1 slots s=some t ∧
      Safety.rangeSafe (profile rest) bounds "slot" slot 6 1 slots s ∧
      DispatchReady Bool.false t ∧ holdsWord t.mem token ∧
      ∀ (r : RegionName) i, (r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) → t.mem r i=s.mem r i := by
  by_cases inside : slot<6
  · obtain ⟨mid,step,safe,retained,tokenRetained,more,frame⟩ := expert_step rest bounds valid
      token slot tokenInside inside s ready tokenReg previous
    obtain ⟨last,runTail,safeTail,result,word,tailFrame⟩ := slot_loop rest bounds valid
      token (slot+1) tokenInside (by omega) mid retained tokenRetained more
    refine ⟨last,?_,?_,result,word,fun r i h=>(tailFrame r i h).trans (frame r i h)⟩
    · rw [range.eq_1]
      simp only [Nat.one_ne_zero,if_false,inside,if_true,bind,Option.bind,step,runTail]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,inside,if_true,step]
      exact ⟨safe,safeTail⟩
  · have eq : slot=6 := by omega
    subst slot
    refine ⟨s,?_,?_,ready,previous,fun _ _ _=>rfl⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 6-slot
decreasing_by omega

theorem token_loop (rest : Algebra Carrier) (bounds : RegionName → Nat) (valid : Bounds bounds)
    (token : Nat) (limit : token≤16) (s : State Carrier) (ready : DispatchReady Bool.false s)
    (untouched : ∀ j : Fin 16, token ≤ j.val → cleared s.mem j)
    (earlier : 0<token → holdsWord s.mem 0) :
    ∃ t, range (profile rest) "token" token 16 1 tokens s=some t ∧
      Safety.rangeSafe (profile rest) bounds "token" token 16 1 tokens s ∧
      DispatchReady Bool.false t ∧ holdsWord t.mem 0 := by
  by_cases active : token<16
  · let seed := s.setReg "token" .nat [] (fun _=>token)
    have tokenReg : seed.regs .nat [] "token"=some (fun _=>token) := by simp [seed,State.setReg]
    obtain ⟨mid,ran,safe,surviving,word,frame⟩ := slot_loop rest bounds valid
      token 0 active (by decide) seed (token_dispatch Bool.false s ready token) tokenReg
      (cleared_first s.mem ⟨token, active⟩ (untouched ⟨token, active⟩ (Nat.le_refl _)))
    have noOther (j : Fin 16) (next : token + 1 ≤ j.val) : cleared mid.mem j := by
      intro col
      have outside (p : Fin 2048) : j.val * 2048 + col.val ≠ token * 2048 + p.val := by
        have h := p.isLt
        omega
      exact (frame "out" _ (Or.inr outside)).trans (untouched j (by omega) col)
    have first : holdsWord mid.mem 0 := by
      by_cases zero : token=0
      · subst token
        exact word
      · have outside (p : Fin 2048) : 0*2048≠token*2048+p.val := by omega
        exact (frame "out" _ (Or.inr outside)).trans (earlier (by omega))
    have oneToken : run (profile rest) tokens seed=some mid := by
      rw [slot_loop_code]
      simp only [run,step,evalOp_unfold,bind,Option.bind,ran]
    have oneSafe : Safety.traceSafeList (profile rest) bounds tokens seed := by
      rw [slot_loop_code,Safety.traceSafeList_cons]
      refine ⟨?_,?_⟩
      · simpa [Safety.stepSafe,evalOp_unfold,Safety.safeOp.eq_def] using safe
      · intro _ _
        simp [Safety.traceSafeList]
    obtain ⟨t,remaining,safeTail,result,output⟩ := token_loop rest bounds valid
      (token+1) (by omega) mid surviving noOther (fun _=>first)
    have oneTokenRun : run (profile rest) tokens
        (s.setReg "token" .nat [] (fun _ => token)) = some mid := oneToken
    refine ⟨t,?_,?_,result,output⟩
    · rw [range.eq_1]
      simp only [Nat.one_ne_zero,if_false,active,if_true,bind,Option.bind,oneTokenRun,remaining]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,active,if_true,oneTokenRun]
      exact ⟨oneSafe,safeTail⟩
  · have eq : token=16 := by omega
    subst token
    refine ⟨s,?_,?_,ready,earlier (by decide)⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 16-token
decreasing_by omega

theorem run_experts (rest : Algebra Carrier) (bounds : RegionName → Nat) (valid : Bounds bounds)
    (s : State Carrier) (ready : DispatchReady Bool.false s) (zeros : ∀ j : Fin 16, cleared s.mem j) :
    ∃ t, run (profile rest) [candidateExperts] s=some t ∧
      Safety.traceSafeList (profile rest) bounds [candidateExperts] s ∧
      DispatchReady Bool.false t ∧ holdsWord t.mem 0 := by
  obtain ⟨t,ran,safe,retained,word⟩ := token_loop rest bounds valid 0 (by decide) s ready
    (fun j _ => zeros j) (fun impossible=>False.elim (Nat.lt_irrefl _ impossible))
  refine ⟨t,?_,?_,retained,word⟩
  · rw [token_loop_code]
    simp only [run,step,evalOp_unfold,bind,Option.bind,ran]
  · rw [token_loop_code,Safety.traceSafeList_cons]
    refine ⟨?_,?_⟩
    · simpa [Safety.stepSafe,evalOp_unfold,Safety.safeOp.eq_def] using safe
    · intro _ _
      simp [Safety.traceSafeList]

#axiomsClean run_experts
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput
