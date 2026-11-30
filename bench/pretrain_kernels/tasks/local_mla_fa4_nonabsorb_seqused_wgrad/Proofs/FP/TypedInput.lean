import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.DerivationExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.IO

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.SequsedWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16 plus16)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 25000000

def sampleCells (r : RegionName) (_ : Nat) : Cell Word :=
  if r = "input0" ∨ r = "input1" then Cell.mk .bf16 (store16 plus16)
  else Cell.mk .real (store32 (FP.Value.zero .fp32))

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := sampleCells}

def vals : (IO.FP.io Word).Inputs := by
  refine (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))))))))
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store16 plus16
  · exact fun _=>store16 plus16

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i <;> rfl

/-- Each region is sized from the same statically declared IO channels. -/
def allocations : List (RegionName × Nat) :=
  List.ofFn (fun i : Fin IO.core.nIn => (IO.core.ibuf i,IO.core.iarity i)) ++
  List.ofFn (fun i : Fin IO.core.nOut => (IO.core.obuf i,IO.core.oarity i)) ++
  List.ofFn (fun i : Fin IO.core.nScr => (IO.core.sbuf i,IO.core.sarity i))

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Word).buffers then
    (allocations.map fun (s,n) => if s=r then n else 0).foldl max 0
  else 0

theorem allocation_names : allocations.map Prod.fst = (IO.FP.io Word).buffers := by
  simp only [allocations,List.map_append,List.map_ofFn]
  rfl

private theorem fold_initial (items : List Nat) (initial : Nat) :
    initial ≤ items.foldl max initial := by
  induction items generalizing initial with
  | nil => simp
  | cons h t IH =>
    exact (Nat.le_max_left initial h).trans (IH _)

private theorem fold_member (items : List Nat) (initial v : Nat) (included : v∈items) :
    v ≤ items.foldl max initial := by
  induction items generalizing initial with
  | nil => simp at included
  | cons h t IH =>
    rcases List.mem_cons.mp included with rfl|remaining
    · exact (Nat.le_max_right initial v).trans (fold_initial t _)
    · exact IH _ remaining

theorem allocation_capacity (r : RegionName) (size : Nat) (known : (r,size)∈allocations) :
    size≤bounds r := by
  have declared : r∈(IO.FP.io Word).buffers := by
    rw [←allocation_names]
    exact List.mem_map.mpr ⟨(r,size),known,rfl⟩
  unfold bounds
  rw [if_pos declared]
  apply fold_member
  refine List.mem_map.mpr ⟨(r,size),known,?_⟩
  simp

theorem input_capacity (i : Fin IO.core.nIn) : IO.core.iarity i≤bounds (IO.core.ibuf i) := by
  apply allocation_capacity
  unfold allocations
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem output_capacity (i : Fin IO.core.nOut) : IO.core.oarity i≤bounds (IO.core.obuf i) := by
  apply allocation_capacity
  unfold allocations
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem scratch_capacity (i : Fin IO.core.nScr) : IO.core.sarity i≤bounds (IO.core.sbuf i) := by
  apply allocation_capacity
  unfold allocations
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem singleton_index_bound {shape : TileShape} {size : Nat} (j : TileIndex shape)
    (h : shape=[size]) : TileShape.linearIndex shape j< size := by
  subst shape
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem input_bound (i : Fin (IO.FP.io Word).inputs.length)
    (j : TileIndex ((IO.FP.io Word).inputs[i]).shape) :
    (IO.FP.io Word).read i vals j < bounds (IO.FP.io Word).inputs[i].buf := by
  let slot : Fin IO.core.nIn := ⟨i.val,by simpa only [IO.FP.io, List.length_ofFn] using i.isLt⟩
  have channel : (IO.FP.io Word).inputs[i] =
      ⟨IO.FP.inputStorage slot, [IO.core.iarity slot], IO.core.ibuf slot⟩ := by
    let entry := fun k : Fin IO.core.nIn =>
      (⟨IO.FP.inputStorage k, [IO.core.iarity k], IO.core.ibuf k⟩ : IOChannel)
    change (List.ofFn entry)[i.val]'i.isLt = entry slot
    exact List.getElem_ofFn i.isLt
  have buffer := congrArg IOChannel.buf channel
  have shape := congrArg IOChannel.shape channel
  change TileShape.linearIndex ((IO.FP.io Word).inputs[i]).shape j < _
  rw [buffer]
  exact (singleton_index_bound j shape).trans_le (input_capacity slot)

theorem output_bound (o : Fin (IO.FP.io Word).outputs.length)
    (j : TileIndex ((IO.FP.io Word).outputs[o]).shape) :
    (IO.FP.io Word).write o vals j < bounds (IO.FP.io Word).outputs[o].buf := by
  let slot : Fin IO.core.nOut := ⟨o.val,by simpa only [IO.FP.io, List.length_ofFn] using o.isLt⟩
  have channel : (IO.FP.io Word).outputs[o] =
      ⟨.bf16, [IO.core.oarity slot], IO.core.obuf slot⟩ := by
    let entry := fun k : Fin IO.core.nOut =>
      (⟨.bf16, [IO.core.oarity k], IO.core.obuf k⟩ : IOChannel)
    change (List.ofFn entry)[o.val]'o.isLt = entry slot
    exact List.getElem_ofFn o.isLt
  have buffer := congrArg IOChannel.buf channel
  have shape := congrArg IOChannel.shape channel
  change TileShape.linearIndex ((IO.FP.io Word).outputs[o]).shape j < _
  rw [buffer]
  exact (singleton_index_bound j shape).trans_le (output_capacity slot)

theorem scratch_bound (k : Fin (IO.FP.io Word).scratch.length)
    (j : TileIndex ((IO.FP.io Word).scratch[k]).shape) :
    (IO.FP.io Word).scratchWrite k vals j < bounds (IO.FP.io Word).scratch[k].buf := by
  let slot : Fin IO.core.nScr := ⟨k.val,by simpa only [IO.FP.io, List.length_ofFn] using k.isLt⟩
  have channel : (IO.FP.io Word).scratch[k] =
      ⟨IO.FP.scratchStorage slot, [IO.core.sarity slot], IO.core.sbuf slot⟩ := by
    let entry := fun k : Fin IO.core.nScr =>
      (⟨IO.FP.scratchStorage k, [IO.core.sarity k], IO.core.sbuf k⟩ : IOChannel)
    change (List.ofFn entry)[k.val]'k.isLt = entry slot
    exact List.getElem_ofFn k.isLt
  have buffer := congrArg IOChannel.buf channel
  have shape := congrArg IOChannel.shape channel
  change TileShape.linearIndex ((IO.FP.io Word).scratch[k]).shape j < _
  rw [buffer]
  exact (singleton_index_bound j shape).trans_le (scratch_capacity slot)

theorem in_bounds : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun k j _=>scratch_bound k j⟩
  intro r absent
  unfold bounds
  rw [if_neg absent]

#axiomsClean inputs
#axiomsClean in_bounds
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.SequsedWitness
