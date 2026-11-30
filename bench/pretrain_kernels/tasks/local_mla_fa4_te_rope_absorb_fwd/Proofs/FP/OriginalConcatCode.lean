import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatCode

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ConcatIndex

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Query

def code (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r66_z = tl.arange($(rows))
    r66_value = tl.where((r66_z % $(192)) < $(128), tl.load($(vmm_1_ptr) + ((((((((r66_z / $(196608)) % $(2)) * $(196608)) + (((r66_z / $(192)) % $(128)) * $(1536)) + (((r66_z / $(24576)) % $(8)) * $(192)) + ((r66_z % $(192)) - $(0))) / $(196608)) % $(2)) * $(196608)) + (((((((r66_z / $(196608)) % $(2)) * $(196608)) + (((r66_z / $(192)) % $(128)) * $(1536)) + (((r66_z / $(24576)) % $(8)) * $(192)) + ((r66_z % $(192)) - $(0))) / $(1536)) % $(128)) * $(1536)) + (((((r66_z / $(196608)) % $(2)) * $(196608)) + (((r66_z / $(192)) % $(128)) * $(1536)) + (((r66_z / $(24576)) % $(8)) * $(192)) + ((r66_z % $(192)) - $(0))) % $(1536))), dtype=tl.bfloat16), tl.load($(vcat_2_ptr) + ((((r66_z / $(196608)) % $(2)) * $(65536)) + (((r66_z / $(24576)) % $(8)) * $(8192)) + (((r66_z / $(192)) % $(128)) * $(64)) + (((r66_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r66_value = r66_value.to(tl.bfloat16)
    r66_value = tl.broadcast_to(r66_value, [$(rows)])
    tl.store($(vcat_4_ptr) + r66_z, r66_value)
  }

theorem source :
    (code 393216).surfaceBody = ((Kernels.original.surfaceBody.drop 342).take 5) := rfl

private theorem exact_layout (rows : Nat) :
    (code rows).surfaceBody = ConcatBlock.program rows ConcatBlock.query := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} :=
  ⟨ConcatBlock.result rows ConcatBlock.query state, by
    rw [exact_layout]
    exact ConcatBlock.ran rest rows ConcatBlock.query state⟩

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (_fit : rows ≤ 393216) (read0 : 393216 ≤ limits "vmm_1")
    (read1 : 131072 ≤ limits "vcat_2") (out : rows ≤ limits "vcat_4") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  rw [exact_layout]
  exact (ConcatBlock.trace rest rows ConcatBlock.query limits state
    (fun i => (query_head_bound i.val).trans_le read0)
    (fun i => (query_rotary_bound i.val).trans_le read1) out).safe

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 393216) (read0 : 393216 ≤ limits "vmm_1")
    (read1 : 131072 ≤ limits "vcat_2") (out : rows ≤ limits "vcat_4") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem readback (rest : Algebra Word) (rows : Nat) (state : State Word) (i : Nat) (inside : i < rows) :
    (evaluate rest rows state).val.mem "vcat_4" i = ConcatBlock.atLane ConcatBlock.query state i :=
  ConcatBlock.readback rows ConcatBlock.query state i inside

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat_4" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i :=
  ConcatBlock.frame rows ConcatBlock.query state r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean readback
#axiomsClean frame

end Query

namespace Key

def code (rows : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_5_ptr : RegionName := "vcat_5"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = tl.where((r67_z % $(192)) < $(128), tl.load($(vmm_3_ptr) + ((((((((r67_z / $(196608)) % $(2)) * $(262144)) + (((r67_z / $(192)) % $(128)) * $(2048)) + (((r67_z / $(24576)) % $(8)) * $(256)) + ((r67_z % $(192)) - $(0))) / $(262144)) % $(2)) * $(262144)) + (((((((r67_z / $(196608)) % $(2)) * $(262144)) + (((r67_z / $(192)) % $(128)) * $(2048)) + (((r67_z / $(24576)) % $(8)) * $(256)) + ((r67_z % $(192)) - $(0))) / $(2048)) % $(128)) * $(2048)) + (((((r67_z / $(196608)) % $(2)) * $(262144)) + (((r67_z / $(192)) % $(128)) * $(2048)) + (((r67_z / $(24576)) % $(8)) * $(256)) + ((r67_z % $(192)) - $(0))) % $(2048))), dtype=tl.bfloat16), tl.load($(vcat_3_ptr) + ((((r67_z / $(196608)) % $(2)) * $(8192)) + (((r67_z / $(192)) % $(128)) * $(64)) + (((r67_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r67_value = r67_value.to(tl.bfloat16)
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(vcat_5_ptr) + r67_z, r67_value)
  }

theorem source :
    (code 393216).surfaceBody = ((Kernels.original.surfaceBody.drop 347).take 5) := rfl

private theorem exact_layout (rows : Nat) :
    (code rows).surfaceBody = ConcatBlock.program rows ConcatBlock.key := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} :=
  ⟨ConcatBlock.result rows ConcatBlock.key state, by
    rw [exact_layout]
    exact ConcatBlock.ran rest rows ConcatBlock.key state⟩

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (_fit : rows ≤ 393216) (read0 : 524288 ≤ limits "vmm_3")
    (read1 : 16384 ≤ limits "vcat_3") (out : rows ≤ limits "vcat_5") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  rw [exact_layout]
  exact (ConcatBlock.trace rest rows ConcatBlock.key limits state
    (fun i => (key_head_bound i.val).trans_le read0)
    (fun i => (key_rotary_bound i.val).trans_le read1) out).safe

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 393216) (read0 : 524288 ≤ limits "vmm_3")
    (read1 : 16384 ≤ limits "vcat_3") (out : rows ≤ limits "vcat_5") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem readback (rest : Algebra Word) (rows : Nat) (state : State Word) (i : Nat) (inside : i < rows) :
    (evaluate rest rows state).val.mem "vcat_5" i = ConcatBlock.atLane ConcatBlock.key state i :=
  ConcatBlock.readback rows ConcatBlock.key state i inside

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat_5" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i :=
  ConcatBlock.frame rows ConcatBlock.key state r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean readback
#axiomsClean frame

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatCode
