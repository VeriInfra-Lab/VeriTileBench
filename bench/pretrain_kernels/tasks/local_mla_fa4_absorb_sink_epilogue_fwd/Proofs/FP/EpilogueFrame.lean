import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.LogitReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.EpilogueFrame

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad

noncomputable section

theorem memory {M : Algebra Word} {limits : RegionName → Nat} {a b : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code a b) (r : RegionName) (absent : code.all (InputFrame.avoids r) = Bool.true) :
    ∀ i, b.mem r i = a.mem r i :=
  fun i => InputFrame.preserved M r i code absent a b ran.ran

theorem packed {M : Algebra Word} {limits : RegionName → Nat} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {w : FP.Value .fp32}
    (ran : Trace M limits code a b) (absent : code.all (InputFrame.avoids r) = Bool.true)
    (known : LogitReadback.Packed a r w) : LogitReadback.Packed b r w :=
  fun g => (memory ran r absent g.val).trans (known g)

theorem region {M : Algebra Word} {limits : RegionName → Nat} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (ran : Trace M limits code a b) (absent : code.all (InputFrame.avoids r) = Bool.true)
    (known : MemoryAs a r n w) : MemoryAs b r n w :=
  fun i inside => (memory ran r absent i).trans (known i inside)

theorem bind {M : Algebra Word} {limits : RegionName → Nat} {a b : State Word}
    {first second : List ComputeStmt} (ran : Trace M limits first a b) (source : first = second) :
    Trace M limits second a b := source ▸ ran

#axiomsClean packed
#axiomsClean region
#axiomsClean bind

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.EpilogueFrame
