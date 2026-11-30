import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.InputStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.MaskInputs
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Start

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6300000

structure Regions where
  nan : RegionName
  ge : RegionName
  widened : RegionName
  sigmoid : RegionName

def originalRegions : Regions := ⟨"literal_nan", "vge", "vto_copy", "vsigmoid"⟩
def candidateRegions : Regions := ⟨"candidate_literal_nan", "candidate_vge", "candidate_vto_copy", "candidate_vsigmoid"⟩

structure Fits (d : Regions) (bounds : RegionName → Nat) : Prop where
  nan : 1 ≤ bounds d.nan
  ge : 32 ≤ bounds d.ge
  widened : 512 ≤ bounds d.widened
  sigmoid : 512 ≤ bounds d.sigmoid
  lengths : 4 ≤ bounds "constantf1ebabb642"
  logits : 512 ≤ bounds "input0"
  keep_lengths : ("constantf1ebabb642" : RegionName) ≠ d.nan
  keep_input_from_nan : ("input0" : RegionName) ≠ d.nan
  keep_input_from_lengths : ("input0" : RegionName) ≠ d.ge
  keep_ge_from_widening : d.ge ≠ d.widened
  keep_ge_from_sigmoid : d.ge ≠ d.sigmoid

def code (d : Regions) : List ComputeStmt :=
  (nanSource 1 d.nan).surfaceBody ++
    (lengthSource 32 d.ge).surfaceBody ++
      (castSource 512 d.widened).surfaceBody ++
        (sigmoidSource 512 d.widened d.sigmoid).surfaceBody

def writes (d : Regions) : List Window :=
  [(d.nan, 1), (d.ge, 32), (d.widened, 512), (d.sigmoid, 512)]

theorem original_source : code originalRegions =
    original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody := rfl

theorem candidate_source : code candidateRegions =
    candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody := rfl

theorem execute (rest : Algebra Word) (d : Regions) (bounds : RegionName → Nat) (fit : Fits d bounds)
    (s : State Word)
    (lengthCells : ∀ i < 4, s.mem "constantf1ebabb642" i = Cell.mk .int (lengths i))
    (logitCells : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i))) :
    ∃ t, Trace (model rest) bounds (code d) s t ∧ Frames (writes d) s t ∧
      (∀ off < 32, t.mem d.ge off = Cell.mk .bool (decide (lengths (off / 8 % 4) ≤ (off % 8 : Nat)))) ∧
      (∀ off < 512, t.mem d.sigmoid off = Cell.mk .real (store32 (witnessSigmoid off))) := by
  let nan := nanRun rest 1 d.nan s
  let masked := lengthRun rest 32 d.ge nan.val
  have nanTrace : Trace (model rest) bounds (nanSource 1 d.nan).surfaceBody s nan.val :=
    ⟨nan.property, nan_safe rest 1 d.nan bounds fit.nan s⟩
  have maskTrace : Trace (model rest) bounds (lengthSource 32 d.ge).surfaceBody nan.val masked.val :=
    ⟨masked.property, length_safe rest 32 d.ge bounds fit.lengths fit.ge nan.val⟩
  have originalLogits (i : Nat) (inside : i < 512) :
      masked.val.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i)) :=
    (length_frame rest 32 d.ge nan.val _ _ (Or.inl fit.keep_input_from_lengths)).trans
      ((nan_frame rest 1 d.nan s _ _ (Or.inl fit.keep_input_from_nan)).trans (logitCells i inside))
  obtain ⟨final, ran, safe, results, frame⟩ :=
    input_stages rest bounds d.widened d.sigmoid fit.logits fit.widened fit.sigmoid masked.val originalLogits
  have stages : Trace (model rest) bounds
      ((castSource 512 d.widened).surfaceBody ++ (sigmoidSource 512 d.widened d.sigmoid).surfaceBody)
      masked.val final := ⟨ran, safe⟩
  have nanFrame : Frames [(d.nan, 1)] s nan.val :=
    fun r off outer => nan_frame rest 1 d.nan s r off (outer (d.nan, 1) (by simp))
  have maskFrame : Frames [(d.ge, 32)] nan.val masked.val :=
    fun r off outer => length_frame rest 32 d.ge nan.val r off (outer (d.ge, 32) (by simp))
  have inputFrame : Frames [(d.widened, 512), (d.sigmoid, 512)] masked.val final :=
    fun r off outer => frame r off (outer (d.widened, 512) (by simp)) (outer (d.sigmoid, 512) (by simp))
  refine ⟨final, nanTrace.concat (maskTrace.concat stages),
    nanFrame.append (maskFrame.append inputFrame), ?_, results⟩
  intro off inside
  apply (frame d.ge off (Or.inl fit.keep_ge_from_widening) (Or.inl fit.keep_ge_from_sigmoid)).trans
  apply length_value rest 32 d.ge nan.val _ off inside
  intro i fitIndex
  exact (nan_frame rest 1 d.nan s _ _ (Or.inl fit.keep_lengths)).trans (lengthCells i fitIndex)

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean execute

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Start
