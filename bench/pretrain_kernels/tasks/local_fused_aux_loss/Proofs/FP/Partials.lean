import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.CandidateBlocks

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1500

theorem rowFold_congr (M : Algebra Carrier) (rows cols cur : Nat)
    (a b : RegionName → Nat → Cell Carrier) (matrix : a "input0" = b "input0")
    (values : Values Carrier .real [cols]) :
    rowFold M rows cols cur a values = rowFold M rows cols cur b values := by
  rw [rowFold.eq_1 M rows cols cur a values, rowFold.eq_1 M rows cols cur b values]
  by_cases inside : cur < rows
  · simp only [inside, ↓reduceIte]
    have same : accumRow M cols cur a values = accumRow M cols cur b values := by
      funext i
      exact congrArg (fun cell => M.binary (some .fp32) .real .add (values i) (cell.read .real))
        (congrFun matrix (cur * cols + i.1.val))
    rw [same]
    exact rowFold_congr M rows cols (cur+2) a b matrix _
  · simp only [inside, ↓reduceIte]
termination_by rows-cur
decreasing_by omega

theorem partialCell_congr (M : Algebra Carrier) (rows cols block : Nat) (q : ℝ)
    (s t : State Carrier) (matrix : s.mem "input0" = t.mem "input0")
    (weights : s.mem "input1" = t.mem "input1") :
    partialCell M rows cols block q s = partialCell M rows cols block q t := by
  simp only [partialCell, partialScalar, rowFold_congr M rows cols block s.mem t.mem matrix, weights]

def partRegion : RegionName := "candidate_vaux_forward_partials"

def blocksExecution (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (bounds : RegionName → Nat) (bound : Bounds rows cols bounds)
    (s : State Carrier) (ready : BlockReady cols s) :
    {t : State Carrier //
      range M "r0_block" cur rows 1 (blockBody rows cols steps q) s = some t ∧
      Safety.rangeSafe M bounds "r0_block" cur rows 1 (blockBody rows cols steps q) s ∧
      (∀ r i, t.mem r i =
        if r = partRegion ∧ cur ≤ i ∧ i < rows then partialCell M rows cols i q s else s.mem r i)} := by
  by_cases inside : cur < rows
  · let next := blockExecution M rows cols steps cur q bounds bound inside s ready
    let tail := blocksExecution M rows cols steps (cur+1) q bounds bound next.val next.property.2.2.1
    refine ⟨tail.val, ?_, ?_, ?_⟩
    · rw [range.eq_1]
      simp only [show (1 : Nat) ≠ 0 by decide, inside, ↓reduceIte, next.property.1, Option.bind_some]
      exact tail.property.1
    · rw [Safety.rangeSafe.eq_1]
      simp only [show (1 : Nat) ≠ 0 by decide, inside, ↓reduceIte, next.property.1]
      exact ⟨next.property.2.1, tail.property.2.1⟩
    · have matrix : next.val.mem "input0" = s.mem "input0" := by
        rw [next.property.2.2.2]
        funext i
        exact State.write_other _ _ _ _ _ _ (Or.inl (by decide))
      have weights : next.val.mem "input1" = s.mem "input1" := by
        rw [next.property.2.2.2]
        funext i
        exact State.write_other _ _ _ _ _ _ (Or.inl (by decide))
      intro r i
      rw [tail.property.2.2, partialCell_congr M rows cols i q _ _ matrix weights]
      by_cases hr : r = partRegion
      · subst r
        by_cases hi : cur = i
        · subst i
          rw [if_neg (by omega), if_pos ⟨rfl, le_rfl, inside⟩, next.property.2.2.2]
          exact State.write_same _ _ _ _
        · rw [next.property.2.2.2, State.write_other (h := Or.inr (Ne.symm hi))]
          by_cases hit : cur ≤ i ∧ i < rows
          · have after : cur + 1 ≤ i := by omega
            rw [if_pos ⟨rfl, after, hit.2⟩, if_pos ⟨rfl, hit⟩]
          · have tailMiss : ¬ (partRegion = partRegion ∧ cur + 1 ≤ i ∧ i < rows) := by
              intro h
              exact hit ⟨by omega, h.2.2⟩
            rw [if_neg tailMiss, if_neg (fun h => hit h.2)]
      · rw [if_neg (by tauto), if_neg (by tauto), next.property.2.2.2]
        exact State.write_other _ _ _ _ _ _ (Or.inl hr)
  · refine ⟨s, ?_, ?_, ?_⟩
    · rw [range.eq_1]
      simp [inside]
    · rw [Safety.rangeSafe.eq_1]
      simp [inside]
    · intro r i
      rw [if_neg (by omega)]
termination_by rows-cur
decreasing_by omega

def setupBlocks (cols : Nat) (s : State Carrier) : State Carrier :=
  (s.setReg "r0_grid" .nat [] (fun _ => 2)).setReg "r0_col" .nat [cols] (columnIndices cols)

theorem setup_ready (cols : Nat) (s : State Carrier) : BlockReady cols (setupBlocks cols s) := by
  exact ⟨by simp [setupBlocks, State.setReg_ne_name], by simp [setupBlocks]⟩

def partialExecution (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier)
    (cfg : s.mem "configurationSmCount" 0 = Cell.mk .nat 1) :
    {t : State Carrier //
      run M ((Kernels.candidate rows cols steps q).surfaceBody.take 3) s = some t ∧
      Safety.traceSafeList M b ((Kernels.candidate rows cols steps q).surfaceBody.take 3) s ∧
      (∀ r i, t.mem r i =
        if r = partRegion ∧ i < rows then partialCell M rows cols i q s else s.mem r i)} := by
  let init := setupBlocks cols s
  let finish := blocksExecution M rows cols steps 0 q b bound init (setup_ready cols s)
  refine ⟨finish.val, ?_, ?_, ?_⟩
  · have runAll := finish.property.1
    simp [Kernels.candidate, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
      evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, cfg]
    change (range M "r0_block" 0 rows 1 (blockBody rows cols steps q) init).bind some = some finish.val
    exact congrArg (fun x => x.bind some) runAll
  · have safeAll := finish.property.2.1
    have runAll := finish.property.1
    simp [Kernels.candidate, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp,
      evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, cfg]
    exact ⟨bound.configuration, safeAll, by split <;> trivial⟩
  · intro r i
    have same : partialCell M rows cols i q init = partialCell M rows cols i q s :=
      partialCell_congr M rows cols i q init s rfl rfl
    simpa only [Nat.zero_le, true_and, same, init, setupBlocks, State.setReg_mem] using finish.property.2.2 r i

#axiomsClean rowFold_congr
#axiomsClean partialCell_congr
#axiomsClean blocksExecution
#axiomsClean setup_ready
#axiomsClean partialExecution
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
