import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceQueryDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceSavedKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.QueryPass

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceQueryAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseOverflowReferenceDots (Half)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 6500000
attribute [local irreducible] relabel

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev slice (start n : Nat) := (body.drop start).take n

def offset : Half → Nat
  | .later => 423
  | .earlier => 489

def output : Half → RegionName
  | .later => "vbmm_9"
  | .earlier => "vbmm_13"

private def pairs (half : Half) : List (RegName × RegName) :=
  match half with
  | .later => []
  | .earlier => [("r81_row","r94_row"), ("r81_col","r94_col"), ("r81_lane","r94_lane"), ("r81_group","r94_group"), ("r81_left","r94_left"), ("r81_right","r94_right"), ("r81_value","r94_value")]

private def regions (half : Half) : List (RegionName × RegionName) :=
  match half with
  | .later => []
  | .earlier => [("vmul_21","vmul_22"),("vto_copy_24","vto_copy_21"),("vbmm_9","vbmm_13")]

private def names (half : Half) : Renaming :=
  let reg := pairs half ++ (pairs half).map Prod.swap
  let mem := regions half ++ (regions half).map Prod.swap
  ⟨equivalence reg (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)
      (by cases half <;> decide +kernel) (by cases half <;> decide +kernel),
    equivalence mem (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)
      (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)⟩

private theorem binding (half : Half) : ProgramCorrespondence (names half)
    (SparseReferenceQueryTile.code 128 192).surfaceBody (slice (offset half) 4) := by
  cases half <;> prove_reduction_correspondence

theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : MemoryAs s (SparseReferenceDerivatives.dScore half) 131072 (fun _ => fp zero32))
    (right : SparseReferenceSavedKeys.WideKey s half) :
    ∃ t, Trace (backend rest) limits (slice (offset half) 4) s t ∧
      MemoryAs t (output half) 196608 (fun _ => fp zero32) := by
  let map := names half
  let seed := relabel map.symm s
  have l : MemoryAs seed "vmul_21" 131072 (fun _ => fp zero32) :=
    source_memory (names := map) (by cases half <;> decide +kernel) left
  have r : MemoryAs seed "vto_copy_24" 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) :=
    source_memory (names := map) (by cases half <;> decide +kernel) right
  have products : SparseReferenceQueryDot.Products seed := by
    intro i j hi hj
    rw [l i hi, r j hj]
    simp only [read_fp]
    cases h : decide (j % 192 = 0) <;> decide +kernel
  obtain ⟨a, run, found⟩ := SparseReferenceQueryDot.execute rest (sourceBounds map limits) seed products
    (by cases half <;> decide +kernel) (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)
  exact ⟨relabel map a, (binding half).transfer_trace (backend rest) limits s a run.ran run.safe,
    target_memory (names := map) (by cases half <;> decide +kernel) found⟩

structure Ready (s : State Word) : Prop where
  first : SparseReferenceFirstAdjoint.Ready s
  laterKey : SparseReferenceSavedKeys.WideKey s .later
  earlierKey : SparseReferenceSavedKeys.WideKey s .earlier
  dQuery : MemoryAs s "vbmm_9" 196608 (fun _ => fp zero32)

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits (body.take 427) s t ∧ Ready t := by
  obtain ⟨a, front, first⟩ := SparseReferenceFirstAdjoint.original rest s input dy
  have earlier := SparseReferenceSavedKeys.recover rest .earlier front first.attention.heads.key
  have later := SparseReferenceSavedKeys.recover rest .later front first.attention.heads.key
  obtain ⟨t, adj, q⟩ := execute rest .later a first.delta later
  have save (r : RegionName) (frame : (slice 423 4).all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r) = Bool.true)
      {n : Nat} {f : Nat → Cell Word} (data : MemoryAs a r n f) : MemoryAs t r n f :=
    fun i hi => (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (backend rest) r i _ frame a t adj.ran).trans (data i hi)
  refine ⟨t, concatenate_prefix (body := body) (offset := 423) (count := 4) front adj,
    ⟨⟨⟨⟨save _ (by decide +kernel) first.attention.heads.query, save _ (by decide +kernel) first.attention.heads.key⟩,
        save _ (by decide +kernel) first.attention.firstQuery, save _ (by decide +kernel) first.attention.secondQuery,
        save _ (by decide +kernel) first.attention.firstProb, save _ (by decide +kernel) first.attention.secondProb,
        save _ (by decide +kernel) first.attention.firstWeight, save _ (by decide +kernel) first.attention.secondWeight,
        save _ (by decide +kernel) first.attention.values, save _ (by decide +kernel) first.attention.gradient,
        save _ (by decide +kernel) first.attention.latent⟩, save _ (by decide +kernel) first.delta,
        save _ (by decide +kernel) first.key, save _ (by decide +kernel) first.value⟩,
      save _ (by decide +kernel) later, save _ (by decide +kernel) earlier, q⟩⟩

#axiomsClean execute
#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceQueryAdjoint
