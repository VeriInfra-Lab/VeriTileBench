import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceFirstAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientFirstWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientSecondWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceSavedKeys

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_dx
open SparseOverflowReferenceDots (Half)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 13000000
attribute [local irreducible] relabel Transfers

private abbrev body := local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original.surfaceBody
private abbrev donor := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
private abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
private abbrev slice (a : List ComputeStmt) (offset n : Nat) := (a.drop offset).take n

def dest : Half → RegionName
  | .earlier => "vto_copy_21"
  | .later => "vto_copy_24"

private def offset : Half → Nat
  | .earlier => 279
  | .later => 331

private def oldOffset : Half → Nat
  | .earlier => 431
  | .later => 554

private def oldDest : Half → RegionName
  | .earlier => "candidate_vto_copy_37"
  | .later => "candidate_vto_copy_45"

private def address : Half → Nat → Nat
  | .earlier => CandidateGradientFirstCasts.address .key
  | .later => CandidateGradientSecondCasts.address .key

private def names (half : Half) : Renaming :=
  let regs : String × String := match half with | .earlier => ("r81","r54") | .later => ("r107","r64")
  ⟨(Equiv.swap (regs.1 ++ "_z") (regs.2 ++ "_z")).trans (Equiv.swap (regs.1 ++ "_value") (regs.2 ++ "_value")),
    (Equiv.swap ("candidate_vcat_4" : RegionName) "vcat_3").trans (Equiv.swap (oldDest half) (dest half))⟩

private theorem binding (half : Half) : ProgramCorrespondence (names half)
    (slice donor (oldOffset half) 5) (slice body (offset half) 5) := by
  cases half <;> prove_reduction_correspondence

private theorem capacity (half : Half) (r : RegionName) (used : r ∈ (["candidate_vcat_4", oldDest half] : List RegionName)) :
    former r = sourceBounds (names half) limits r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl <;> cases half <;> decide +kernel

private theorem bounded (M : Algebra Word) (half : Half) :
    Transfers M former (sourceBounds (names half) limits) (slice donor (oldOffset half) 5) := by
  cases half
  · have covers := capacity .later
    prove_bound_transfer covers
  · have covers := capacity .earlier
    prove_bound_transfer covers

abbrev WideKey (s : State Word) (half : Half) :=
  MemoryAs s (dest half) 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))

private abbrev Head (s : State Word) :=
  MemoryAs s "vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))

private theorem cast (rest : Algebra Word) (half : Half) (s : State Word) (before : Head s) :
    ∃ t, Trace (backend rest) limits (slice body (offset half) 5) s t ∧ WideKey t half := by
  let M := backend rest
  let map := names half
  let seed := relabel map.symm s
  have words : MemoryAs seed "candidate_vcat_4" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) :=
    source_memory (names := map) (by cases half <;> decide +kernel) before
  have evaluated : ∃ a, Trace M former (slice donor (oldOffset half) 5) seed a ∧
      MemoryAs a (oldDest half) 196608 (fun i => CandidateGradientFirstCasts.widened M
        (seed.mem "candidate_vcat_4" (address half i))) := by
    cases half
    · exact CandidateGradientSecondCasts.execute M .key seed
    · exact CandidateGradientFirstCasts.execute M .key seed
  obtain ⟨a, ran, written⟩ := evaluated
  have expected : MemoryAs a (oldDest half) 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
    intro i hi
    have fit : address half i < 393216 := by
      cases half
      · exact CandidateGradientSecondCasts.address_fit .key i
      · exact CandidateGradientFirstCasts.address_fit .key i
    have same : address half i % 192 = i % 192 := by
      cases half <;> dsimp only [address,CandidateGradientFirstCasts.address,CandidateGradientSecondCasts.address] <;> omega
    have recorded := written i hi
    change a.mem (oldDest half) i = CandidateGradientFirstCasts.widened M (seed.mem "candidate_vcat_4" (address half i)) at recorded
    rw [recorded, words _ fit]
    dsimp only
    rw [same]
    simp only [CandidateGradientFirstCasts.widened, read_bf]
    rfl
  have moved := (binding half).transfer_trace M limits s a ran.ran (trace M former (sourceBounds map limits) _ (bounded M half) _ ran.safe)
  exact ⟨_, moved, target_memory (names := map) (by cases half <;> decide +kernel) expected⟩

private theorem read_written {M : Algebra Word} {s t : State Word} {a b c : List ComputeStmt}
    {r w : RegionName} {n m : Nat} {old new : Nat → Cell Word}
    (complete : run M (a ++ (b ++ c)) s = some t) (after : MemoryAs t r n old)
    (saved : (b ++ c).all (avoids r) = Bool.true) (kept : c.all (avoids w) = Bool.true)
    (inside : ∀ x, MemoryAs x r n old → ∃ y, Trace M limits b x y ∧ MemoryAs y w m new) : MemoryAs t w m new := by
  rw [run_append] at complete
  cases pre : run M a s with
  | none => simp [pre] at complete
  | some x =>
    have rest : run M (b ++ c) x = some t := by simpa only [pre, Option.bind_some] using complete
    have data : MemoryAs x r n old := fun i hi =>
      (preserved M r i _ saved x t rest).symm.trans (after i hi)
    obtain ⟨y, blockRun, found⟩ := inside x data
    have last := rest
    rw [run_append,blockRun.ran] at last
    exact fun i hi => (preserved M w i _ kept y t last).trans (found i hi)

theorem recover (rest : Algebra Word) (half : Half) {s t : State Word}
    (run : Trace (backend rest) limits (body.take 423) s t) (after : Head t) : WideKey t half := by
  let pre := body.take (offset half)
  let instruction := slice body (offset half) 5
  let tail := slice body (offset half + 5) (423 - (offset half + 5))
  have layout : pre ++ (instruction ++ tail) = body.take 423 := by cases half <;> rfl
  apply read_written (a := pre) (b := instruction) (c := tail) (layout.symm ▸ run.ran) after
    (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)
  exact cast rest half

#axiomsClean recover
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceSavedKeys
