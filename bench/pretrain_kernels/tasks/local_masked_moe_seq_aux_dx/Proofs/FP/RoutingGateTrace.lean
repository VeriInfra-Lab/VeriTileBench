import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingSelectionTrace

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (sequenceLengths sequenceExpertCount)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7200000

structure GateRegions where
  ge : RegionName
  present : RegionName
  normalized : RegionName
  enabled : RegionName
  mask : RegionName
  score : RegionName
  count : RegionName

def originalGates : GateRegions :=
  ⟨"vge", "vto_copy_2", "vdiv", "vbitwise_not", "vbitwise_and", "vmul", "vsum_2"⟩

def candidateGates : GateRegions :=
  ⟨"candidate_vge", "candidate_vto_copy_2", "candidate_vdiv", "candidate_vbitwise_not",
    "candidate_vmul", "candidate_vmul_1", "candidate_vsum_2"⟩

def GateRegions.countNames (d : GateRegions) : ExpertCount.Names := ⟨d.mask, d.count⟩

structure GateFits (d : GateRegions) (bounds : RegionName → Nat) : Prop where
  ge : 32 ≤ bounds d.ge
  present : 512 ≤ bounds d.present
  normalized : 512 ≤ bounds d.normalized
  enabled : 32 ≤ bounds d.enabled
  mask : 512 ≤ bounds d.mask
  score : 512 ≤ bounds d.score
  count : 64 ≤ bounds d.count
  keep_present : d.present ≠ d.enabled
  keep_normalized : d.normalized ≠ d.enabled
  keep_normalized_after_mask : d.normalized ≠ d.mask
  keep_enabled : d.enabled ≠ d.mask
  keep_mask : d.mask ≠ d.score
  keep_score : d.score ≠ d.count
  keep_enabled_after_score : d.enabled ≠ d.score
  keep_enabled_after_count : d.enabled ≠ d.count

def gateCode (d : GateRegions) : List ComputeStmt :=
  (activeSource 32 d.ge d.enabled).surfaceBody ++
    (routingSource 512 d.present d.enabled d.mask).surfaceBody ++
      (selectedScoreSource 512 d.normalized d.enabled d.score).surfaceBody ++
        ExpertCount.code d.countNames

def gateWrites (d : GateRegions) : List Window :=
  [(d.enabled, 32), (d.mask, 512), (d.score, 512), (d.count, 64)]

theorem original_gate_source : gateCode originalGates =
    original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ original17.surfaceBody := rfl

theorem candidate_gate_source : gateCode candidateGates =
    candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody := rfl

private theorem length_nat (index : Nat) (inside : index < 4) :
    lengths index = Int.ofNat (sequenceLengths.getD index 0) := by
  interval_cases index <;> decide +kernel

theorem invert_length (row : Nat) :
    Bool.not (decide (lengths (row / 8 % 4) ≤ (row % 8 : Nat))) = active row := by
  have inside := Nat.mod_lt (row / 8) (by decide : 0 < 4)
  rw [length_nat _ inside]
  let size := sequenceLengths.getD (row / 8 % 4) 0
  let lane := row % 8
  change Bool.not (decide (Int.ofNat size ≤ Int.ofNat lane)) = decide (lane < size)
  by_cases earlier : lane < size
  · have notLe : ¬ Int.ofNat size ≤ Int.ofNat lane :=
      fun h => (Nat.not_le.mpr earlier) (Int.ofNat_le.mp h)
    rw [decide_eq_false notLe, decide_eq_true earlier] <;> rfl
  · have le : Int.ofNat size ≤ Int.ofNat lane := Int.ofNat_le.mpr (Nat.le_of_not_gt earlier)
    rw [decide_eq_true le, decide_eq_false earlier] <;> rfl

def maskedScore (off : Nat) : FP.Value .fp32 :=
  FP.mul .ieeeValue (scoreAt (Sort.lastRow off) (Sort.laneOf off))
    (if active (off / 16) then FP.Value.ofBits .fp32 0x3f800000 else FP.Value.zero .fp32)

theorem execute_gates (rest : Algebra Word) (d : GateRegions) (bounds : RegionName → Nat)
    (fit : GateFits d bounds) (s : State Word)
    (ge : ∀ off < 32, s.mem d.ge off = Cell.mk .bool
      (decide (lengths (off / 8 % 4) ≤ (off % 8 : Nat))))
    (present : ∀ off < 512, s.mem d.present off =
      Cell.mk .bool (selected (off / 16) (off % 16)))
    (normalized : ∀ off < 512, s.mem d.normalized off =
      Cell.mk .real (store32 (scoreAt (Sort.lastRow off) (Sort.laneOf off)))) :
    ∃ t, Trace (model rest) bounds (gateCode d) s t ∧ Frames (gateWrites d) s t ∧
      (∀ i : Fin 64, t.mem d.count i.val = Cell.mk .int
        (Int.ofNat (sequenceExpertCount (i.val / 16) (i.val % 16)))) ∧
      (∀ i < 512, t.mem d.score i = Cell.mk .real (store32 (maskedScore i))) ∧
      (∀ row < 32, t.mem d.enabled row = Cell.mk .bool (active row)) := by
  let enabled := activeRun rest 32 d.ge d.enabled s
  let routed := routingRun rest 512 d.present d.enabled d.mask enabled.val
  let scores := selectedScoreRun rest 512 d.normalized d.enabled d.score routed.val
  have enabledTrace : Trace (model rest) bounds (activeSource 32 d.ge d.enabled).surfaceBody s enabled.val :=
    ⟨enabled.property, active_safe rest 32 d.ge d.enabled bounds fit.ge fit.enabled s⟩
  have routeTrace : Trace (model rest) bounds
      (routingSource 512 d.present d.enabled d.mask).surfaceBody enabled.val routed.val :=
    ⟨routed.property, routing_safe rest 512 d.present d.enabled d.mask bounds fit.present fit.enabled fit.mask enabled.val⟩
  have scoreTrace : Trace (model rest) bounds
      (selectedScoreSource 512 d.normalized d.enabled d.score).surfaceBody routed.val scores.val :=
    ⟨scores.property, selectedScore_safe rest 512 d.normalized d.enabled d.score bounds
      fit.normalized fit.enabled fit.score routed.val⟩
  have enabledCell (row : Nat) (inside : row < 32) :
      enabled.val.mem d.enabled row = Cell.mk .bool (active row) := by
    simpa only [invert_length] using active_value rest 32 d.ge d.enabled s (Nat.le_refl _) row inside _ (ge row inside)
  have maskCells (off : Nat) (inside : off < 512) :
      routed.val.mem d.mask off = Cell.mk .bool (maskValue off) := by
    have row : off / 16 < 32 := by omega
    have still := (active_frame rest 32 d.ge d.enabled s d.present off (Or.inl fit.keep_present)).trans
      (present off inside)
    exact routing_value rest 512 d.present d.enabled d.mask enabled.val (Nat.le_refl _)
      off inside _ _ still (enabledCell _ row)
  have scoreCells (off : Nat) (inside : off < 512) :
      scores.val.mem d.score off = Cell.mk .real (store32 (maskedScore off)) := by
    have row : off / 16 < 32 := by omega
    have input := (routing_frame rest 512 d.present d.enabled d.mask enabled.val d.normalized off
      (Or.inl fit.keep_normalized_after_mask)).trans
        ((active_frame rest 32 d.ge d.enabled s d.normalized off (Or.inl fit.keep_normalized)).trans
          (normalized off inside))
    have enabledStill := (routing_frame rest 512 d.present d.enabled d.mask enabled.val d.enabled (off / 16)
      (Or.inl fit.keep_enabled)).trans (enabledCell _ row)
    exact selectedScore_value rest 512 d.normalized d.enabled d.score routed.val (Nat.le_refl _)
      off inside _ _ input enabledStill
  have maskStill (off : Nat) (inside : off < 512) :
      scores.val.mem d.mask off = Cell.mk .bool (maskValue off) :=
    (selectedScore_frame rest 512 d.normalized d.enabled d.score routed.val d.mask off
      (Or.inl fit.keep_mask)).trans (maskCells off inside)
  obtain ⟨final, ran, safe, countCells, finalFrame⟩ :=
    ExpertCount.execute d.countNames (model rest) bounds fit.mask fit.count scores.val
  have countTrace : Trace (model rest) bounds (ExpertCount.code d.countNames) scores.val final := ⟨ran, safe⟩
  have enabledFrame := single_frame d.enabled 32 s enabled.val (active_frame rest 32 d.ge d.enabled s)
  have routeFrame := single_frame d.mask 512 enabled.val routed.val
    (routing_frame rest 512 d.present d.enabled d.mask enabled.val)
  have scoreFrame := single_frame d.score 512 routed.val scores.val
    (selectedScore_frame rest 512 d.normalized d.enabled d.score routed.val)
  have countFrame := single_frame d.count 64 scores.val final finalFrame
  refine ⟨final, enabledTrace.concat (routeTrace.concat (scoreTrace.concat countTrace)),
    enabledFrame.append (routeFrame.append (scoreFrame.append countFrame)), ?_, ?_, ?_⟩
  · intro i
    simpa only [expert_count_word d.countNames scores.val i.val i.isLt maskStill] using countCells i
  · intro i inside
    exact (finalFrame d.score i (Or.inl fit.keep_score)).trans (scoreCells i inside)
  · intro row inside
    exact (finalFrame d.enabled row (Or.inl fit.keep_enabled_after_count)).trans
      ((selectedScore_frame rest 512 d.normalized d.enabled d.score routed.val d.enabled row
        (Or.inl fit.keep_enabled_after_score)).trans
        ((routing_frame rest 512 d.present d.enabled d.mask enabled.val d.enabled row
          (Or.inl fit.keep_enabled)).trans (enabledCell row inside)))

#axiomsClean original_gate_source
#axiomsClean candidate_gate_source
#axiomsClean invert_length
#axiomsClean execute_gates

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing
