import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.StartTrace
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.NormalizationTrace
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingGateTrace

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Prefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside Window)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness (sequenceExpertCount)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7100000

structure Regions where
  start : Start.Regions
  normalize : Normalize.Regions
  selection : Routing.Regions
  gates : Routing.GateRegions

def originalRegions : Regions :=
  ⟨Start.originalRegions, Normalize.originalRegions, Routing.originalRegions, Routing.originalGates⟩

def candidateRegions : Regions :=
  ⟨Start.candidateRegions, Normalize.candidateRegions, Routing.candidateRegions, Routing.candidateGates⟩

def normalizationWrites (d : Normalize.Regions) : List Window :=
  [(d.summed, 32), (d.denominator, 32), (d.normalized, 512), (d.flags, 512), (d.filtered, 512)]

def code (d : Regions) : List ComputeStmt :=
  Start.code d.start ++ Normalize.code d.normalize ++ Routing.code d.selection ++ Routing.gateCode d.gates

def writes (d : Regions) : List Window :=
  Start.writes d.start ++ normalizationWrites d.normalize ++ Routing.writes d.selection ++ Routing.gateWrites d.gates

def originalTail : List ComputeStmt :=
    original18.surfaceBody ++
    original19.surfaceBody ++
    original20.surfaceBody ++
    original21.surfaceBody ++
    original22.surfaceBody ++
    original23.surfaceBody ++
    original24.surfaceBody ++
    original25.surfaceBody ++
    original26.surfaceBody ++
    original27.surfaceBody ++
    original28.surfaceBody ++
    original29.surfaceBody ++
    original30.surfaceBody ++
    original31.surfaceBody ++
    original32.surfaceBody ++
    original33.surfaceBody ++
    original34.surfaceBody ++
    original35.surfaceBody ++
    original36.surfaceBody ++
    original37.surfaceBody ++
    original38.surfaceBody ++
    original39.surfaceBody ++
    original40.surfaceBody ++
    original41.surfaceBody ++
    original42.surfaceBody ++
    original43.surfaceBody ++
    original44.surfaceBody ++
    original45.surfaceBody

theorem original_split :
    VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.Kernels.original.surfaceBody =
      code originalRegions ++ originalTail := rfl

#axiomsClean original_split

def candidateTail : List ComputeStmt :=
    candidate18.surfaceBody ++
    candidate19.surfaceBody ++
    candidate20.surfaceBody ++
    candidate21.surfaceBody ++
    candidate22.surfaceBody ++
    candidate23.surfaceBody ++
    candidate24.surfaceBody ++
    candidate25.surfaceBody ++
    candidate26.surfaceBody ++
    candidate27.surfaceBody ++
    candidate28.surfaceBody ++
    candidate29.surfaceBody ++
    candidate30.surfaceBody ++
    candidate31.surfaceBody ++
    candidate32.surfaceBody ++
    candidate33.surfaceBody ++
    candidate34.surfaceBody ++
    candidate35.surfaceBody ++
    candidate36.surfaceBody ++
    candidate37.surfaceBody ++
    candidate38.surfaceBody ++
    candidate39.surfaceBody ++
    candidate40.surfaceBody ++
    candidate41.surfaceBody ++
    candidate42.surfaceBody ++
    candidate43.surfaceBody

theorem candidate_split :
    VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.Kernels.candidate.surfaceBody =
      code candidateRegions ++ candidateTail := rfl

#axiomsClean candidate_split

structure Fits (d : Regions) : Prop where
  start : Start.Fits d.start bounds
  normalize : Normalize.Fits d.normalize bounds
  selection : Routing.Fits d.selection bounds
  gates : Routing.GateFits d.gates bounds
  sigmoid : d.normalize.sigmoid = d.start.sigmoid
  normalized : d.gates.normalized = d.normalize.normalized
  clean : d.selection.sort.clean = d.normalize.filtered
  present : d.gates.present = d.selection.present
  ge : d.gates.ge = d.start.ge
  keep_ge_norm : d.gates.ge ∉ (normalizationWrites d.normalize).map Prod.fst
  keep_ge_select : d.gates.ge ∉ (Routing.writes d.selection).map Prod.fst
  keep_scores : d.gates.normalized ∉ (Routing.writes d.selection).map Prod.fst
  keep_sigmoids_after_norm : d.start.sigmoid ∉ (normalizationWrites d.normalize).map Prod.fst
  keep_sigmoids_after_select : d.start.sigmoid ∉ (Routing.writes d.selection).map Prod.fst
  keep_sigmoids_after_gates : d.start.sigmoid ∉ (Routing.gateWrites d.gates).map Prod.fst
  keep_denom_after_select : d.normalize.denominator ∉ (Routing.writes d.selection).map Prod.fst
  keep_denom_after_gates : d.normalize.denominator ∉ (Routing.gateWrites d.gates).map Prod.fst

theorem original_fits : Fits originalRegions := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem candidate_fits : Fits candidateRegions := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  · constructor <;> decide +kernel
  all_goals decide +kernel

private theorem region_outside (regions : List Window) (region : RegionName) (off : Nat)
    (absent : region ∉ regions.map Prod.fst) : Outside regions region off := by
  intro written known
  left
  intro same
  apply absent
  rw [same]
  exact List.mem_map.mpr ⟨written, known, rfl⟩

theorem execute (rest : Algebra Word) (d : Regions) (fit : Fits d) :
    ∃ t, Trace (model rest) bounds (code d) sample t ∧ Frames (writes d) sample t ∧
      (∀ i : Fin 64, t.mem d.gates.count i.val = Cell.mk .int
        (Int.ofNat (sequenceExpertCount (i.val / 16) (i.val % 16)))) ∧
      (∀ off < 512, t.mem d.gates.score off = Cell.mk .real (store32 (Routing.maskedScore off))) ∧
      (∀ off < 512, t.mem d.start.sigmoid off = Cell.mk .real (store32 (witnessSigmoid off))) ∧
      (∀ row < 32, t.mem d.normalize.denominator row = Cell.mk .real (store32 (Normalize.denominatorAt row))) ∧
      (∀ row < 32, t.mem d.gates.enabled row = Cell.mk .bool (Routing.active row)) := by
  obtain ⟨started, startTrace, startFrame, lengthsAt, sigmoidsAt⟩ :=
    Start.execute rest d.start bounds fit.start sample (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨normalized, normTrace, cleanAt, scoresAt, denominators, keptNorm⟩ :=
    Normalize.execute rest d.normalize bounds fit.normalize started (by simpa only [fit.sigmoid] using sigmoidsAt)
  have normFrame : Frames (normalizationWrites d.normalize) started normalized :=
    fun r i outer => keptNorm r i (outer (d.normalize.summed, 32) (by simp [normalizationWrites]))
      (outer (d.normalize.denominator, 32) (by simp [normalizationWrites]))
      (outer (d.normalize.normalized, 512) (by simp [normalizationWrites]))
      (outer (d.normalize.flags, 512) (by simp [normalizationWrites]))
      (outer (d.normalize.filtered, 512) (by simp [normalizationWrites]))
  obtain ⟨selected, selectionTrace, selectionFrame, selectionAt⟩ :=
    Routing.execute_selection rest d.selection bounds fit.selection normalized (by simpa only [fit.clean] using cleanAt)
  have lengthsAfterSelection (i : Nat) (inside : i < 32) :
      selected.mem d.gates.ge i = Cell.mk .bool
        (decide (lengths (i / 8 % 4) ≤ (i % 8 : Nat))) := by
    exact (selectionFrame _ _ (region_outside _ _ _ fit.keep_ge_select)).trans
      ((normFrame _ _ (region_outside _ _ _ fit.keep_ge_norm)).trans
        (by simpa only [fit.ge] using lengthsAt i inside))
  have selectionAfter (i : Nat) (inside : i < 512) :
      selected.mem d.gates.present i =
        Cell.mk .bool (Routing.selected (i / 16) (i % 16)) := by
    simpa only [fit.present] using selectionAt ⟨i, inside⟩
  have scoresAfter (i : Nat) (inside : i < 512) :
      selected.mem d.gates.normalized i = Cell.mk .real (store32 (scoreAt (Sort.lastRow i) (Sort.laneOf i))) :=
    (selectionFrame _ _ (region_outside _ _ _ fit.keep_scores)).trans
      (by simpa only [fit.normalized] using scoresAt ⟨i, inside⟩)
  obtain ⟨final, gateTrace, gateFrame, counts, scores, enabled⟩ :=
    Routing.execute_gates rest d.gates bounds fit.gates selected lengthsAfterSelection selectionAfter scoresAfter
  refine ⟨final, startTrace.concat (normTrace.concat (selectionTrace.concat gateTrace)),
    startFrame.append (normFrame.append (selectionFrame.append gateFrame)), counts, scores, ?_, ?_, enabled⟩
  · intro off inside
    exact (gateFrame _ _ (region_outside _ _ _ fit.keep_sigmoids_after_gates)).trans
      ((selectionFrame _ _ (region_outside _ _ _ fit.keep_sigmoids_after_select)).trans
        ((normFrame _ _ (region_outside _ _ _ fit.keep_sigmoids_after_norm)).trans (sigmoidsAt off inside)))
  · intro row inside
    exact (gateFrame _ _ (region_outside _ _ _ fit.keep_denom_after_gates)).trans
      ((selectionFrame _ _ (region_outside _ _ _ fit.keep_denom_after_select)).trans (denominators row inside))

#axiomsClean original_fits
#axiomsClean candidate_fits
#axiomsClean execute

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Prefix
