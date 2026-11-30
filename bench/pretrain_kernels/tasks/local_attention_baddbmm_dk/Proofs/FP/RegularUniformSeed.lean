import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSeed

namespace VeriTile.Triton.FP.BaddbmmMask.RegularUniform
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option linter.unusedVariables false

def upstreamFP32 (row : Fin 128) (g : Fin 2) (q k : Fin 128) :=
  if RegularGradient.hasUpstream row g q then one32 else zero32

def upstreamBF16 (row : Fin 128) (g : Fin 2) (q k : Fin 128) :=
  if RegularGradient.hasUpstream row g q then one16 else zero16

theorem seed_dot (row : Fin 128) (g : Fin 2) (q k : Fin 128) :
    wordDot 128 (KeyGradient.gradLane (RegularGradient.hasUpstream row g q)) (fun _=>one16)=upstreamFP32 row g q k := by
  cases h : RegularGradient.hasUpstream row g q <;> simp only [upstreamFP32,h,if_true,if_false] <;> decide +kernel

theorem seed_narrow (row : Fin 128) (g : Fin 2) (q k : Fin 128) :
    FP.cast .bf16 .ieeeValue (upstreamFP32 row g q k)=upstreamBF16 row g q k := by
  unfold upstreamFP32 upstreamBF16
  split <;> decide +kernel

theorem seed_widen (row : Fin 128) (g : Fin 2) (q k : Fin 128) :
    FP.cast .fp32 .ieeeValue (upstreamBF16 row g q k)=upstreamFP32 row g q k := by
  unfold upstreamFP32 upstreamBF16
  split <;> decide +kernel

theorem silent_seed (row : Fin 128) (g : Fin 2) (q k : Fin 128)
    (inactive : ¬(g.val=0 ∧ q=row)) : upstreamFP32 row g q k=zero32 := by
  have off : RegularGradient.hasUpstream row g q=Bool.false := by
    unfold RegularGradient.hasUpstream
    exact decide_eq_false_iff_not.mpr inactive
  simp [upstreamFP32,off]

theorem active_seed (row : Fin 128) (k : Fin 128) : upstreamFP32 row 0 row k=one32 := by
  simp [upstreamFP32,RegularGradient.hasUpstream]

#axiomsClean seed_dot
#axiomsClean seed_narrow
#axiomsClean seed_widen
end
end VeriTile.Triton.FP.BaddbmmMask.RegularUniform
