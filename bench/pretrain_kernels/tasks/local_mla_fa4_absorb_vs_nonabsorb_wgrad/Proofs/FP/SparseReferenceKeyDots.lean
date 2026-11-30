import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseEarlyValueAdjoint.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateKeyDots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceKeyDots

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (model MemoryAs fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open SparseReferenceValueDots (Half)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceSparseEarlyValueAdjoint (donorBody targetBody former limits slice)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
attribute [local irreducible] relabel Transfers

private abbrev SourceHalf := local_mla_fa4_nonabsorb_sink_wgrad.CandidateKeyDots.Half

private def donor : Half → SourceHalf
  | .later => .later
  | .earlier => .earlier

def start : Half → Nat
  | .later => 419
  | .earlier => 471

def query : Half → RegionName
  | .later => "vto_copy_24"
  | .earlier => "vto_copy_21"

def delta : Half → RegionName
  | .later => "vmul_21"
  | .earlier => "vmul_22"

def output : Half → RegionName
  | .later => "vbmm_8"
  | .earlier => "vbmm_11"

private def assemble (source target : String) (ports : List RegionName) (destinations : List RegionName) : Renaming :=
  let suffixes := ["row", "col", "lane", "group", "left", "right", "value"]
  ⟨suffixes.foldl (fun e suffix => e.trans (Equiv.swap (source ++ "_" ++ suffix) (target ++ "_" ++ suffix)))
    (Equiv.refl _),
   (ports.zip destinations).foldl (fun e pair => e.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private def names : Half → Renaming
  | .later => assemble "r87" "r80" ["candidate_vto_copy_27", "candidate_vmul_22", "candidate_vbmm_8"]
      ["vto_copy_24", "vmul_21", "vbmm_8"]
  | .earlier => assemble "r98" "r90" ["candidate_vto_copy_23", "candidate_vmul_23", "candidate_vbmm_11"]
      ["vto_copy_21", "vmul_22", "vbmm_11"]

private def ports (half : Half) : List RegionName :=
  [(donor half).query, (donor half).gradient, (donor half).output]

private theorem capEq (half : Half) :
    (ports half).all (fun r => decide (former r = sourceBounds (names half) limits r)) = Bool.true := by
  cases half <;> decide +kernel

private theorem capacity (half : Half) (r : RegionName) (h : r ∈ ports half) :
    former r = sourceBounds (names half) limits r :=
  of_decide_eq_true (List.all_eq_true.mp (capEq half) r h)

private theorem binding (half : Half) :
    ProgramCorrespondence (names half) (slice donorBody (donor half).start 4) (slice targetBody (start half) 4) := by
  cases half <;> prove_reduction_correspondence

private theorem bounded (M : Algebra Word) (half : Half) :
    Transfers M former (sourceBounds (names half) limits) (slice donorBody (donor half).start 4) := by
  cases half <;> prove_bound_transfer capacity

theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (q : MemoryAs s (query half) 196608 (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))))
    (d : MemoryAs s (delta half) 131072 (fun _ => fp zero32)) :
    ∃ t, Trace (model rest) limits (slice targetBody (start half) 4) s t ∧
      MemoryAs t (output half) 196608 (fun _ => fp zero32) := by
  let map := names half
  have qName : map.regions (donor half).query = query half := by cases half <;> decide +kernel
  have dName : map.regions (donor half).gradient = delta half := by cases half <;> decide +kernel
  obtain ⟨t, ran, values⟩ := local_mla_fa4_nonabsorb_sink_wgrad.CandidateKeyDots.execute rest (donor half)
    (relabel map.symm s) (source_memory (names := map) qName q) (source_memory (names := map) dName d)
  have bound := trace (model rest) former (sourceBounds map limits) _ (bounded (model rest) half) _ ran.safe
  have out : map.regions (donor half).output = output half := by cases half <;> decide +kernel
  exact ⟨relabel map t, (binding half).transfer_trace (model rest) limits s t ran.ran bound,
    target_memory (names := map) out values⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceKeyDots
