import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryProductsExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyRotaryProductsExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyRotaryConcatenationExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17000000

def code (layout : Layout) : List ComputeStmt :=
  QueryDifference.code layout ++
    (QueryConcatenation.code layout ++ (KeyDifference.code layout ++ KeyConcatenation.code layout))

def writes (layout : Layout) : List (RegionName × Nat) :=
  QueryDifference.writes layout ++
    (QueryConcatenation.writes layout ++ (KeyDifference.writes layout ++ KeyConcatenation.writes layout))

structure Fits (layout : Layout) : Prop where
  queryDifference : (QueryDifference.capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true
  queryConcat : (QueryConcatenation.capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true
  keyDifference : (KeyDifference.capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true
  keyConcat : (KeyConcatenation.capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true

theorem original_fits : Fits originalLayout := by constructor <;> decide +kernel

theorem candidate_fits : Fits candidateLayout := by constructor <;> decide +kernel

theorem execute (layout : Layout) (rest : Algebra Word) (s : State Word) (fit : Fits layout)
    (query : MemoryAs s (layout.region "vmm_1") 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (latent : MemoryAs s (layout.region "vmm_2") 81920
      (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (code layout) s t ∧
      MemoryAs t (layout.region "vcat") 131072 (fun _ => bf plus16) ∧
      MemoryAs t (layout.region "vcat_1") 16384 (fun _ => bf plus16) ∧
      Frames (writes layout) s t := by
  obtain ⟨s0,ran0,diff0,kept0⟩ := QueryDifference.execute layout rest s fit.queryDifference query
  have query0 := retain_words kept0
    (by simp [QueryDifference.writes, Layout.region, String.append_right_inj]) query
  obtain ⟨s1,ran1,rope0,kept1⟩ :=
    QueryConcatenation.execute layout rest s0 fit.queryConcat query0 diff0
  have latent1 := retain_words (kept0.append kept1)
    (by simp [QueryDifference.writes, QueryConcatenation.writes, Layout.region, String.append_right_inj]) latent
  obtain ⟨s2,ran2,diff1,kept2⟩ := KeyDifference.execute layout rest s1 fit.keyDifference latent1
  have latent2 := retain_words kept2
    (by simp [KeyDifference.writes, Layout.region, String.append_right_inj]) latent1
  obtain ⟨t,ran3,rope1,kept3⟩ := KeyConcatenation.execute layout rest s2 fit.keyConcat latent2 diff1
  have queryRope := retain_words (kept2.append kept3)
    (by simp [KeyDifference.writes, KeyConcatenation.writes, Layout.region, String.append_right_inj]) rope0
  exact ⟨t, ran0.concat (ran1.concat (ran2.concat ran3)), queryRope, rope1,
    kept0.append (kept1.append (kept2.append kept3))⟩

#axiomsClean execute

theorem original_source : (Kernels.original.surfaceBody.drop 213).take 70 = code originalLayout := rfl

theorem candidate_source : (Kernels.candidate.surfaceBody.drop 196).take 70 = code candidateLayout := rfl

#axiomsClean original_source
#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution
