import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.IO
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise

namespace VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.ChunkedLM (bf f32 signed)
open VeriTile.Triton.FP.ChunkedLM.WGrad (inputWord upstream16)
noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 30000000

def sampleCells (r : RegionName) (i : Nat) : Cell Word :=
  if r = "parameter1" then (Cell.mk .int (0 : Int))
  else if r = "parameter2" then (Cell.mk .real (store32 one32))
  else if r = "input0" then (Cell.mk .bf16 (store16 (inputWord i)))
  else if r = "input1" then (Cell.mk .bf16 (store16 upstream16))
  else Cell.mk .bf16 (store16 plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := sampleCells}

def vals : (IO.FP.io Word).Inputs :=
  Fin.cases (fun _=>store16 plus16)
    (Fin.cases (fun _=>(0:Int)) (Fin.cases (fun _=>store32 one32)
      (Fin.cases (fun j=>store16 (inputWord j.1.val))
      (Fin.cases (fun _=>store16 upstream16) (fun i=>Fin.elim0 i)))))

theorem typed : (IO.FP.io Word).InputCells vals sample := by
  intro slot j _
  fin_cases slot <;> try rfl
  change TileIndex [20480] at j
  change bf (inputWord (TileShape.linearIndex [20480] j)) = bf (inputWord j.1.val)
  simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem admitted : IO.FP.admissible vals := by
  intro j
  change (0:Int)≤0 ∧ (0:Int)<1024
  decide

def regionSizes : List (RegionName × Nat) := [
  (("parameter0" : RegionName), 65536),
  (("parameter1" : RegionName), 320),
  (("parameter2" : RegionName), 320),
  (("input0" : RegionName), 20480),
  (("input1" : RegionName), 1),
  (("out" : RegionName), 65536),
  (("vmul" : RegionName), 65536),
  (("vgt" : RegionName), 320),
  (("vto_copy" : RegionName), 320),
  (("vmm" : RegionName), 327680),
  (("vto_copy_1" : RegionName), 327680),
  (("vmax_1_value" : RegionName), 320),
  (("vmax_1_index" : RegionName), 320),
  (("vsub" : RegionName), 327680),
  (("vexp" : RegionName), 327680),
  (("vsum_1" : RegionName), 320),
  (("vto_copy_2" : RegionName), 1),
  (("vmul_2" : RegionName), 320),
  (("vneg_1" : RegionName), 320),
  (("vneg_2" : RegionName), 320),
  (("vsub_3" : RegionName), 327680),
  (("vexp_1" : RegionName), 327680),
  (("vdiv" : RegionName), 320),
  (("vmul_3" : RegionName), 327680),
  (("vneg_3" : RegionName), 327680),
  (("vsum_4" : RegionName), 320),
  (("vadd" : RegionName), 320),
  (("vneg_4" : RegionName), 327680),
  (("vscatter_add" : RegionName), 320),
  (("vgather_1" : RegionName), 320),
  (("vadd_1" : RegionName), 320),
  (("vadd_2" : RegionName), 327680),
  (("vscatter" : RegionName), 327680),
  (("vgather_2" : RegionName), 320),
  (("vadd_3" : RegionName), 320),
  (("vadd_4" : RegionName), 327680),
  (("vscatter_1" : RegionName), 327680),
  (("vto_copy_3" : RegionName), 327680),
  (("vmm_1" : RegionName), 65536),
  (("candidate_vmul" : RegionName), 65536),
  (("candidate_vgt" : RegionName), 320),
  (("candidate_vto_copy" : RegionName), 320),
  (("candidate_vto_copy_5" : RegionName), 1),
  (("candidate_vmm_4" : RegionName), 98304),
  (("candidate_vto_copy_6" : RegionName), 98304),
  (("candidate_vmax_5_value" : RegionName), 96),
  (("candidate_vmax_5_index" : RegionName), 96),
  (("candidate_vsub_12" : RegionName), 98304),
  (("candidate_vexp_4" : RegionName), 98304),
  (("candidate_vsum_10" : RegionName), 96),
  (("candidate_vlog_4" : RegionName), 96),
  (("candidate_vgather_4" : RegionName), 96),
  (("candidate_vsub_13" : RegionName), 96),
  (("candidate_vsub_14" : RegionName), 96),
  (("candidate_vneg_4" : RegionName), 96),
  (("candidate_vmul_5" : RegionName), 96),
  (("candidate_vsum_11" : RegionName), 1),
  (("candidate_vmul_6" : RegionName), 1),
  (("candidate_vmul_7" : RegionName), 1),
  (("candidate_vmul_8" : RegionName), 96),
  (("candidate_vneg_5" : RegionName), 96),
  (("candidate_vneg_6" : RegionName), 96),
  (("candidate_vsub_15" : RegionName), 98304),
  (("candidate_vexp_5" : RegionName), 98304),
  (("candidate_vdiv" : RegionName), 96),
  (("candidate_vmul_9" : RegionName), 98304),
  (("candidate_vneg_7" : RegionName), 98304),
  (("candidate_vsum_12" : RegionName), 96),
  (("candidate_vadd_4" : RegionName), 96),
  (("candidate_vneg_8" : RegionName), 98304),
  (("candidate_vscatter_add" : RegionName), 96),
  (("candidate_vgather_5" : RegionName), 96),
  (("candidate_vadd_5" : RegionName), 96),
  (("candidate_vadd_6" : RegionName), 98304),
  (("candidate_vscatter" : RegionName), 98304),
  (("candidate_vgather_6" : RegionName), 96),
  (("candidate_vadd_7" : RegionName), 96),
  (("candidate_vadd_8" : RegionName), 98304),
  (("candidate_vscatter_1" : RegionName), 98304),
  (("candidate_vto_copy_7" : RegionName), 98304),
  (("candidate_vto_copy_8" : RegionName), 98304),
  (("candidate_vto_copy_9" : RegionName), 6144),
  (("candidate_vmm_6" : RegionName), 65536),
  (("candidate_vadd_9" : RegionName), 65536),
  (("candidate_vmm_7" : RegionName), 98304),
  (("candidate_vto_copy_10" : RegionName), 98304),
  (("candidate_vmax_6_value" : RegionName), 96),
  (("candidate_vmax_6_index" : RegionName), 96),
  (("candidate_vsub_16" : RegionName), 98304),
  (("candidate_vexp_6" : RegionName), 98304),
  (("candidate_vsum_13" : RegionName), 96),
  (("candidate_vlog_5" : RegionName), 96),
  (("candidate_vgather_7" : RegionName), 96),
  (("candidate_vsub_17" : RegionName), 96),
  (("candidate_vsub_18" : RegionName), 96),
  (("candidate_vneg_9" : RegionName), 96),
  (("candidate_vmul_10" : RegionName), 96),
  (("candidate_vsum_14" : RegionName), 1),
  (("candidate_vmul_11" : RegionName), 1),
  (("candidate_vmul_12" : RegionName), 1),
  (("candidate_vmul_13" : RegionName), 96),
  (("candidate_vneg_10" : RegionName), 96),
  (("candidate_vneg_11" : RegionName), 96),
  (("candidate_vsub_19" : RegionName), 98304),
  (("candidate_vexp_7" : RegionName), 98304),
  (("candidate_vdiv_1" : RegionName), 96),
  (("candidate_vmul_14" : RegionName), 98304),
  (("candidate_vneg_12" : RegionName), 98304),
  (("candidate_vsum_15" : RegionName), 96),
  (("candidate_vadd_10" : RegionName), 96),
  (("candidate_vneg_13" : RegionName), 98304),
  (("candidate_vscatter_add_1" : RegionName), 96),
  (("candidate_vgather_8" : RegionName), 96),
  (("candidate_vadd_11" : RegionName), 96),
  (("candidate_vadd_12" : RegionName), 98304),
  (("candidate_vscatter_2" : RegionName), 98304),
  (("candidate_vgather_9" : RegionName), 96),
  (("candidate_vadd_13" : RegionName), 96),
  (("candidate_vadd_14" : RegionName), 98304),
  (("candidate_vscatter_3" : RegionName), 98304),
  (("candidate_vto_copy_11" : RegionName), 98304),
  (("candidate_vto_copy_12" : RegionName), 98304),
  (("candidate_vto_copy_13" : RegionName), 6144),
  (("candidate_vmm_9" : RegionName), 65536),
  (("candidate_vadd_15" : RegionName), 65536),
  (("candidate_vmm_10" : RegionName), 98304),
  (("candidate_vto_copy_14" : RegionName), 98304),
  (("candidate_vmax_7_value" : RegionName), 96),
  (("candidate_vmax_7_index" : RegionName), 96),
  (("candidate_vsub_20" : RegionName), 98304),
  (("candidate_vexp_8" : RegionName), 98304),
  (("candidate_vsum_16" : RegionName), 96),
  (("candidate_vlog_6" : RegionName), 96),
  (("candidate_vgather_10" : RegionName), 96),
  (("candidate_vsub_21" : RegionName), 96),
  (("candidate_vsub_22" : RegionName), 96),
  (("candidate_vneg_14" : RegionName), 96),
  (("candidate_vmul_15" : RegionName), 96),
  (("candidate_vsum_17" : RegionName), 1),
  (("candidate_vmul_16" : RegionName), 1),
  (("candidate_vmul_17" : RegionName), 1),
  (("candidate_vmul_18" : RegionName), 96),
  (("candidate_vneg_15" : RegionName), 96),
  (("candidate_vneg_16" : RegionName), 96),
  (("candidate_vsub_23" : RegionName), 98304),
  (("candidate_vexp_9" : RegionName), 98304),
  (("candidate_vdiv_2" : RegionName), 96),
  (("candidate_vmul_19" : RegionName), 98304),
  (("candidate_vneg_17" : RegionName), 98304),
  (("candidate_vsum_18" : RegionName), 96),
  (("candidate_vadd_16" : RegionName), 96),
  (("candidate_vneg_18" : RegionName), 98304),
  (("candidate_vscatter_add_2" : RegionName), 96),
  (("candidate_vgather_11" : RegionName), 96),
  (("candidate_vadd_17" : RegionName), 96),
  (("candidate_vadd_18" : RegionName), 98304),
  (("candidate_vscatter_4" : RegionName), 98304),
  (("candidate_vgather_12" : RegionName), 96),
  (("candidate_vadd_19" : RegionName), 96),
  (("candidate_vadd_20" : RegionName), 98304),
  (("candidate_vscatter_5" : RegionName), 98304),
  (("candidate_vto_copy_15" : RegionName), 98304),
  (("candidate_vto_copy_16" : RegionName), 98304),
  (("candidate_vto_copy_17" : RegionName), 6144),
  (("candidate_vmm_12" : RegionName), 65536),
  (("candidate_vadd_21" : RegionName), 65536),
  (("candidate_vmm_13" : RegionName), 32768),
  (("candidate_vto_copy_18" : RegionName), 32768),
  (("candidate_vmax_8_value" : RegionName), 32),
  (("candidate_vmax_8_index" : RegionName), 32),
  (("candidate_vsub_24" : RegionName), 32768),
  (("candidate_vexp_10" : RegionName), 32768),
  (("candidate_vsum_19" : RegionName), 32),
  (("candidate_vlog_7" : RegionName), 32),
  (("candidate_vgather_13" : RegionName), 32),
  (("candidate_vsub_25" : RegionName), 32),
  (("candidate_vsub_26" : RegionName), 32),
  (("candidate_vneg_19" : RegionName), 32),
  (("candidate_vmul_20" : RegionName), 32),
  (("candidate_vsum_20" : RegionName), 1),
  (("candidate_vmul_21" : RegionName), 1),
  (("candidate_vmul_22" : RegionName), 1),
  (("candidate_vmul_23" : RegionName), 32),
  (("candidate_vneg_20" : RegionName), 32),
  (("candidate_vneg_21" : RegionName), 32),
  (("candidate_vsub_27" : RegionName), 32768),
  (("candidate_vexp_11" : RegionName), 32768),
  (("candidate_vdiv_3" : RegionName), 32),
  (("candidate_vmul_24" : RegionName), 32768),
  (("candidate_vneg_22" : RegionName), 32768),
  (("candidate_vsum_21" : RegionName), 32),
  (("candidate_vadd_22" : RegionName), 32),
  (("candidate_vneg_23" : RegionName), 32768),
  (("candidate_vscatter_add_3" : RegionName), 32),
  (("candidate_vgather_14" : RegionName), 32),
  (("candidate_vadd_23" : RegionName), 32),
  (("candidate_vadd_24" : RegionName), 32768),
  (("candidate_vscatter_6" : RegionName), 32768),
  (("candidate_vgather_15" : RegionName), 32),
  (("candidate_vadd_25" : RegionName), 32),
  (("candidate_vadd_26" : RegionName), 32768),
  (("candidate_vscatter_7" : RegionName), 32768),
  (("candidate_vto_copy_19" : RegionName), 32768),
  (("candidate_vto_copy_20" : RegionName), 32768),
  (("candidate_vto_copy_21" : RegionName), 2048),
  (("candidate_vmm_15" : RegionName), 65536),
  (("candidate_vadd_27" : RegionName), 65536),
  (("candidate_vto_copy_22" : RegionName), 65536)]

def bounds (r : RegionName) : Nat :=
  if r∈(IO.FP.io Word).buffers then (regionSizes.lookup r).getD 0 else 0

theorem linear_single {n : Nat} (j : TileIndex [n]) :
    TileShape.linearIndex [n] j < n := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem linear_bounded (c : IOChannel) (h : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [h]
  exact linear_single

theorem scratch_shapes :
    (IO.FP.io Word).scratch.all (fun c => decide (c.shape = [bounds c.buf])) = Bool.true := by
  decide +kernel

theorem bounded : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r away
    simp only [bounds,if_neg away]
  · intro slot j _
    fin_cases slot
    all_goals exact linear_single j
  · intro slot j _
    fin_cases slot
    exact linear_single j
  · intro k j _
    let c := (IO.FP.io Word).scratch[k]
    have mem : c ∈ (IO.FP.io Word).scratch := List.getElem_mem k.isLt
    have shape : c.shape = [bounds c.buf] :=
      of_decide_eq_true (List.all_eq_true.mp scratch_shapes c mem)
    exact linear_bounded c shape j

#axiomsClean typed
#axiomsClean admitted
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FPWitness
