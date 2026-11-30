import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateGradientJoin

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardSource (targetBody donorBody slice former limits)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000
attribute [local irreducible] Transfers

private inductive Part
  | query | key | value

private def offset : Part → Nat
  | .query => 672
  | .key => 677
  | .value => 682

private def firstPort : Part → RegionName
  | .query => "candidate_vto_copy_41"
  | .key => "candidate_vto_copy_42"
  | .value => "candidate_vto_copy_43"

private def secondPort : Part → RegionName
  | .query => "candidate_vto_copy_49"
  | .key => "candidate_vto_copy_50"
  | .value => "candidate_vto_copy_51"

private def output : Part → RegionName
  | .query => "candidate_vcat_7"
  | .key => "candidate_vcat_8"
  | .value => "candidate_vcat_9"

private def registers : Part → List (RegName × RegName)
  | .query => []
  | .key => [("r132_z", "r133_z"), ("r132_value", "r133_value")]
  | .value => [("r132_z", "r134_z"), ("r132_value", "r134_value")]

private def regions (kind : Part) : List (RegionName × RegionName) :=
  [("candidate_vto_copy_49", firstPort kind), ("candidate_vto_copy_58", secondPort kind),
   ("candidate_vcat_12", output kind)]

private def names (kind : Part) : Renaming :=
  ⟨(registers kind).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (regions kind).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem source (kind : Part) :
    ProgramCorrespondence (names kind) (slice donorBody 674 5) (slice targetBody (offset kind) 5) := by
  cases kind <;> prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vto_copy_49", "candidate_vto_copy_58", "candidate_vcat_12"]

private theorem capacity (kind : Part) (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds (names kind) limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds (names kind) limits p)) = Bool.true := by
    cases kind <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r seen)

private theorem bounded (M : Algebra Word) (kind : Part) :
    Transfers M former (sourceBounds (names kind) limits) (slice donorBody 674 5) := by
  have fits := capacity kind
  prove_bound_transfer fits

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem one (rest : Algebra Word) (kind : Part) (s : State Word)
    (left : MemoryAs s (firstPort kind) 262144 (fun _ => bf plus16))
    (right : MemoryAs s (secondPort kind) 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset kind) 5) s t ∧
      MemoryAs t (output kind) 524288 (fun _ => bf plus16) := by
  let rename := names kind
  obtain ⟨t, numerical, words⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientJoin.execute
    rest .key (relabel rename.symm s)
    (source_memory (names := rename) (source := "candidate_vto_copy_49")
      (by cases kind <;> decide +kernel) left)
    (source_memory (names := rename) (source := "candidate_vto_copy_58")
      (by cases kind <;> decide +kernel) right)
  have safe := trace (backend rest) former (sourceBounds rename limits) (slice donorBody 674 5)
    (bounded (backend rest) kind) _ numerical.safe
  exact ⟨relabel rename t, (source kind).transfer_trace (backend rest) limits s t numerical.ran safe,
    target_memory (names := rename) (source := "candidate_vcat_12") (target := output kind)
      (by cases kind <;> decide +kernel) words⟩

private theorem keep {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits body s t) (frame : body.all (avoids r) = Bool.true) (known : MemoryAs s r n v) :
    MemoryAs t r n v :=
  fun i fit => (preserved M r i _ frame s t ran.ran).trans (known i fit)

private theorem layout :
    slice targetBody 672 5 ++ (slice targetBody 677 5 ++ slice targetBody 682 5) = slice targetBody 672 15 := rfl

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_7" 524288 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_8" 524288 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : CandidateBackwardPass.Ready .first s) (second : CandidateBackwardPass.Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 672 15) s t ∧ Ready t := by
  obtain ⟨a, query, q⟩ := one rest .query s first.query second.query
  obtain ⟨b, key, k⟩ := one rest .key a
    (keep query (by decide +kernel) first.key) (keep query (by decide +kernel) second.key)
  obtain ⟨t, value, v⟩ := one rest .value b
    (keep (query.concat key) (by decide +kernel) first.value)
    (keep (query.concat key) (by decide +kernel) second.value)
  exact ⟨t, pin (query.concat (key.concat value)) layout,
    ⟨keep (key.concat value) (by decide +kernel) q, keep value (by decide +kernel) k, v⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateGradientJoin
