import bench.bug_detection.tasks.gemma_one_plus_w_bf16.Proofs.FP.Source
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Model

namespace VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (x16 x32 square width32 totalSquare eps32 invRMS weight32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000

abbrev model := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model

def tiny16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x0040
def tiny32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x00400000
def twice16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4380
def tinyNormalized : FP.Value .fp32 := FP.Value.ofBits .fp32 0x00008000
def effectiveWeight : FP.Value .fp32 := FP.Value.ofBits .fp32 0x49800008
def originalWord : FP.Value .bf16 := FP.Value.ofBits .bf16 0x0680

def sampleWord (col : Nat) : FP.Value .bf16 :=
  if col=0 then tiny16
  else if col<3 then zero16
  else if col=3 then twice16 else x16

def squareAtColumn (col : Nat) : FP.Value .fp32 :=
  let f := FP.cast .fp32 .ieeeValue (sampleWord col)
  FP.mul .ieeeValue f f

def squareAt (i : Fin 2048) : FP.Value .fp32 := squareAtColumn i.val

theorem sum_of_squares :
    (List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (squareAt j)) zero32 = totalSquare := by
  change (List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (squareAtColumn j.val)) zero32 = totalSquare
  let step := (fun carry (col : Nat) => FP.add .ieeeValue carry (squareAtColumn col))
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 2048 step zero32]
  change (List.range' 0 2048).foldl step zero32 = totalSquare
  have prefix256 : (List.range' 0 256).foldl step zero32 = (FP.Value.ofBits .fp32 0x4a800000) := by
    decide +kernel
  have prefix512 : (List.range' 0 512).foldl step zero32 = (FP.Value.ofBits .fp32 0x4b000000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 256 256, prefix256]
    change (List.range' 256 256).foldl step (FP.Value.ofBits .fp32 0x4a800000) = (FP.Value.ofBits .fp32 0x4b000000)
    decide +kernel
  have prefix768 : (List.range' 0 768).foldl step zero32 = (FP.Value.ofBits .fp32 0x4b400000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 512 256, prefix512]
    change (List.range' 512 256).foldl step (FP.Value.ofBits .fp32 0x4b000000) = (FP.Value.ofBits .fp32 0x4b400000)
    decide +kernel
  have prefix1024 : (List.range' 0 1024).foldl step zero32 = (FP.Value.ofBits .fp32 0x4b800000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 768 256, prefix768]
    change (List.range' 768 256).foldl step (FP.Value.ofBits .fp32 0x4b400000) = (FP.Value.ofBits .fp32 0x4b800000)
    decide +kernel
  have prefix1280 : (List.range' 0 1280).foldl step zero32 = (FP.Value.ofBits .fp32 0x4ba00000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1024 256, prefix1024]
    change (List.range' 1024 256).foldl step (FP.Value.ofBits .fp32 0x4b800000) = (FP.Value.ofBits .fp32 0x4ba00000)
    decide +kernel
  have prefix1536 : (List.range' 0 1536).foldl step zero32 = (FP.Value.ofBits .fp32 0x4bc00000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1280 256, prefix1280]
    change (List.range' 1280 256).foldl step (FP.Value.ofBits .fp32 0x4ba00000) = (FP.Value.ofBits .fp32 0x4bc00000)
    decide +kernel
  have prefix1792 : (List.range' 0 1792).foldl step zero32 = (FP.Value.ofBits .fp32 0x4be00000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1536 256, prefix1536]
    change (List.range' 1536 256).foldl step (FP.Value.ofBits .fp32 0x4bc00000) = (FP.Value.ofBits .fp32 0x4be00000)
    decide +kernel
  have prefix2048 : (List.range' 0 2048).foldl step zero32 = totalSquare := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1792 256, prefix1792]
    change (List.range' 1792 256).foldl step (FP.Value.ofBits .fp32 0x4be00000) = totalSquare
    decide +kernel
  exact prefix2048

theorem tiny_widen : FP.cast .fp32 .ieeeValue tiny16 = tiny32 := by decide +kernel
theorem tiny_normalized : FP.mul .ieeeValue tiny32 invRMS = tinyNormalized := by decide +kernel
theorem scale_word : FP.add .ieeeValue one32 weight32 = effectiveWeight := by decide +kernel
theorem original_word :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue tinyNormalized effectiveWeight) = originalWord := by
  decide +kernel
theorem candidate_word :
    FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue tinyNormalized) (FP.cast .bf16 .ieeeValue effectiveWeight) =
      zero16 := by decide +kernel

theorem literal_one_at (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real 1.0 = value32 one32 := by
  rw [show (1.0 : ℝ)=1 by norm_num]
  norm_num [model,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model,VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph.model,
    VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.base,
    VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word]
  intro impossible
  cases impossible

#axiomsClean sum_of_squares
#axiomsClean tiny_widen
#axiomsClean tiny_normalized
#axiomsClean scale_word
#axiomsClean original_word
#axiomsClean candidate_word
#axiomsClean literal_one_at
end
end VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
