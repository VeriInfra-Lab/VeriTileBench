import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertValues
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (half32 half16 scale32 epsilon32 sparse_dot singleWord)
noncomputable section

abbrev downWord := FP.Value.ofBits .bf16 0x3f85
abbrev originalResult := FP.Value.ofBits .bf16 0x3e7b
abbrev candidateResult := FP.Value.ofBits .bf16 0x3e7a

def routeWeight : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.div .ieeeValue half32
    (FP.add .ieeeValue (FP.Value.ofBits .fp32 0x40400000) epsilon32)) scale32

def weightActivation (activation : FP.Value .bf16) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue activation) routeWeight)

def singleDown (activation down : FP.Value .bf16) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (wordDot 640
    (fun i=>singleWord activation i.val) (fun i=>singleWord down i.val))

theorem late_weight :
    weightActivation (singleDown half16 downWord)=originalResult := by
  unfold singleDown
  rw [sparse_dot 639 half16 downWord (FP.Value.ofBits .fp32 0x3f050000)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem early_weight :
    singleDown (weightActivation half16) downWord=candidateResult := by
  have scaled : weightActivation half16=FP.Value.ofBits .bf16 0x3e71 := by decide +kernel
  unfold singleDown
  rw [scaled, sparse_dot 639 (FP.Value.ofBits .bf16 0x3e71) downWord
    (FP.Value.ofBits .fp32 0x3e7a6a00) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem no_contribution : weightActivation zero16=zero16 := by decide +kernel

theorem different : originalResult≠candidateResult := by decide +kernel

#axiomsClean late_weight
#axiomsClean early_weight
#axiomsClean no_contribution
#axiomsClean different
end
end VeriTile.Triton.FP.MoEPacked
