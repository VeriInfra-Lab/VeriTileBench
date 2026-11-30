import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularUniformSeed
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularUniformWords

namespace VeriTile.Triton.FP.BaddbmmMask.RegularGradient
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000

def inner (candidate : Bool) (seed : Fin 128) (g : Fin 2) (q : Fin 128) : FP.Value .fp32 :=
  (List.finRange 128).foldl (fun acc k=>FP.add .ieeeValue acc
    (FP.mul .ieeeValue (RegularUniform.upstreamFP32 seed g q k) (KeyGradient.probability32 candidate q k))) zero32

def raw (candidate : Bool) (seed : Fin 128) (g : Fin 2) (q k : Fin 128) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.sub .ieeeValue (RegularUniform.upstreamFP32 seed g q k) (inner candidate seed g q))
    (KeyGradient.probability32 candidate q k)

theorem inner_inactive (candidate : Bool) (seed : Fin 128) (g : Fin 2) (q : Fin 128)
    (inactive : ¬(g.val=0 ∧ q=seed)) : inner candidate seed g q=zero32 := by
  simp only [inner,RegularUniform.silent_seed seed g q _ inactive]
  exact silent_row candidate q

theorem raw_inactive (candidate : Bool) (seed : Fin 128) (g : Fin 2) (q k : Fin 128)
    (inactive : ¬(g.val=0 ∧ q=seed)) : raw candidate seed g q k=zero32 := by
  simp only [raw,RegularUniform.silent_seed seed g q k inactive,inner_inactive candidate seed g q inactive]
  exact inactive_softmax_gradient candidate q k

theorem raw_active (candidate : Bool) (k : Fin 128) :
    raw candidate RegularUniform.seed 0 RegularUniform.seed k=RegularUniform.active candidate k := by
  simp only [raw,inner,RegularUniform.active_seed]
  rfl

theorem zero_scale : RegularUniform.scale zero32=zero16 := by decide +kernel

theorem old_key_cell (g : Fin 2) (q : Fin 128) :
    RegularUniform.scale (raw Bool.false RegularUniform.seed g q 0) =
      if g.val=0 then RegularUniform.keyColumn q else zero16 := by
  by_cases hg : g.val=0
  · have eq : g=(0 : Fin 2) := Fin.ext hg
    subst g
    by_cases hq : q=RegularUniform.seed
    · subst q
      rw [raw_active]
      simp [RegularUniform.keyColumn]
    · rw [raw_inactive Bool.false RegularUniform.seed 0 q 0 (not_and_of_not_right _ hq),zero_scale]
      simp [RegularUniform.keyColumn,hq]
  · rw [raw_inactive Bool.false RegularUniform.seed g q 0 (not_and_of_not_left _ hg),zero_scale]
    simp [hg]

theorem new_key_cell (g : Fin 2) (q : Fin 128) : raw Bool.true RegularUniform.seed g q 0=zero32 := by
  by_cases live : g.val=0 ∧ q=RegularUniform.seed
  · have eq : g=(0 : Fin 2) := Fin.ext live.1
    rw [eq,live.2,raw_active]
    exact RegularUniform.candidate_zero 0
  · exact raw_inactive Bool.true RegularUniform.seed g q 0 live

theorem old_query_cell (k : Fin 128) :
    RegularUniform.scale (raw Bool.false RegularUniform.seed 0 RegularUniform.seed k) = RegularUniform.queryRow k := by
  rw [raw_active]
  rfl

theorem new_query_cell (k : Fin 128) :
    raw Bool.true RegularUniform.seed 0 RegularUniform.seed k=zero32 := by
  rw [raw_active]
  exact RegularUniform.candidate_zero k

#axiomsClean old_key_cell
#axiomsClean new_key_cell
#axiomsClean old_query_cell
#axiomsClean new_query_cell
end
end VeriTile.Triton.FP.BaddbmmMask.RegularGradient
