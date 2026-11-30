import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs FirstHeadRows)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

theorem memory {s t : State Word} {r : RegionName} {n : Nat} {cells : Nat → Cell Word}
    (frame : ∀ i, t.mem r i = s.mem r i) (words : MemoryAs s r n cells) :
    MemoryAs t r n cells :=
  fun i inside => (frame i).trans (words i inside)

theorem head_rows {s t : State Word} {r : RegionName} {heads : Nat} {cells : Fin 128 → Cell Word}
    (frame : ∀ i, t.mem r i = s.mem r i) (words : FirstHeadRows s r heads cells) :
    FirstHeadRows t r heads cells :=
  fun g i => (frame _).trans (words g i)

theorem framed_heads {s t : State Word} {r : RegionName} {heads : Nat} {cells : Fin 128 → Cell Word}
    {writes : List (RegionName × Nat)} (frame : Frames writes s t)
    (outside : r ∉ writes.map Prod.fst) (words : FirstHeadRows s r heads cells) :
    FirstHeadRows t r heads cells := by
  apply head_rows ?_ words
  intro i
  apply frame r i
  intro port present
  exact Or.inl (fun h => outside (List.mem_map.mpr ⟨port, present, h.symm⟩))

theorem concatenate_prefix {M : Algebra Word} {limits : RegionName → Nat} {body : List ComputeStmt}
    {s t u : State Word} {offset count : Nat}
    (ranBefore : Trace M limits (body.take offset) s t)
    (block : Trace M limits ((body.drop offset).take count) t u) :
    Trace M limits (body.take (offset + count)) s u :=
  (List.take_add (l := body) (i := offset) (j := count)).symm ▸ ranBefore.concat block

theorem concatenate_tail {M : Algebra Word} {limits : RegionName → Nat} {body : List ComputeStmt}
    {s t u : State Word} {offset : Nat}
    (ranBefore : Trace M limits (body.take offset) s t)
    (tail : Trace M limits (body.drop offset) t u) :
    Trace M limits body s u :=
  List.take_append_drop offset body ▸ ranBefore.concat tail

theorem covered {limits : RegionName → Nat} {ports : List (RegionName × Nat)}
    (fits : ports.all (fun p => decide (p.2 ≤ limits p.1)) = Bool.true) :
    ∀ r n, (r,n) ∈ ports → n ≤ limits r :=
  fun r n member => of_decide_eq_true (List.all_eq_true.mp fits (r,n) member)

end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames
