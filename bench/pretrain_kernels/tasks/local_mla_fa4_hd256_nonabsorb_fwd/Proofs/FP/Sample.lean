import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.IO

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (rawProjection rawQuery rawKey one16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 14000000

def queryProjection (i : Nat) : FP.Value .fp32 :=
  if i%512=0 then rawProjection else zero32

def keyProjection (i : Nat) : FP.Value .fp32 :=
  if i/512<256 ∧ i%512=0 then rawProjection else zero32

def queryHeads (i : Nat) : FP.Value .fp32 :=
  if i/256%256=0 ∧ i%256=0 then rawQuery else zero32

def keyHeads (i : Nat) : FP.Value .fp32 :=
  if i/256%448=0 ∧ i%256=0 then rawKey else zero32

def tokens (i : Nat) : FP.Value .bf16 :=
  if i%512=0 then one16 else plus16

def witnessCells (r : RegionName) (i : Nat) : Cell Word :=
  if r = "parameter0" then (Cell.mk .real (store32 (queryProjection i)))
  else if r = "parameter1" then (Cell.mk .real (store32 zero32))
  else if r = "parameter2" then (Cell.mk .real (store32 (queryHeads i)))
  else if r = "parameter3" then (Cell.mk .real (store32 (keyProjection i)))
  else if r = "parameter4" then (Cell.mk .real (store32 zero32))
  else if r = "parameter5" then (Cell.mk .real (store32 (keyHeads i)))
  else if r = "parameter6" then (Cell.mk .real (store32 zero32))
  else if r = "input0" then (Cell.mk .bf16 (store16 (tokens i)))
  else Cell.mk .bf16 (store16 plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := witnessCells}

abbrev io := IO.FP.io Word

def inputVals : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 zero32)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val)) (fun i => Fin.elim0 i))))))))

theorem linear_cell {n : Nat} (j : TileIndex [n]) :
    TileShape.linearIndex [n] j=j.1.val := by
  simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem typed : io.InputCells inputVals sample := by
  intro i j _
  fin_cases i <;> try rfl
  · change TileIndex [131072] at j
    change Cell.mk .real (store32 (queryProjection (TileShape.linearIndex [131072] j))) =
      Cell.mk .real (store32 (queryProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [524288] at j
    change Cell.mk .real (store32 (queryHeads (TileShape.linearIndex [524288] j))) =
      Cell.mk .real (store32 (queryHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [163840] at j
    change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [163840] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [917504] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [917504] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]


def regionSizes : List (RegionName × Nat) := [
  (("parameter0" : RegionName),131072),
  (("parameter1" : RegionName),256),
  (("parameter2" : RegionName),524288),
  (("parameter3" : RegionName),163840),
  (("parameter4" : RegionName),256),
  (("parameter5" : RegionName),917504),
  (("parameter6" : RegionName),1048576),
  (("input0" : RegionName),131072),
  (("out" : RegionName),131072),
  (("vmul" : RegionName),131072),
  (("vmul_1" : RegionName),256),
  (("vadd" : RegionName),256),
  (("vmul_2" : RegionName),524288),
  (("vmul_3" : RegionName),163840),
  (("vmul_4" : RegionName),256),
  (("vadd_1" : RegionName),256),
  (("vmul_5" : RegionName),917504),
  (("vmul_6" : RegionName),1048576),
  (("vto_copy" : RegionName),131072),
  (("vto_copy_1" : RegionName),256),
  (("vto_copy_2" : RegionName),524288),
  (("vto_copy_3" : RegionName),163840),
  (("vto_copy_4" : RegionName),256),
  (("vto_copy_5" : RegionName),917504),
  (("vto_copy_6" : RegionName),1048576),
  (("vtriu" : RegionName),16384),
  (("vmasked_fill" : RegionName),32768),
  (("vmm" : RegionName),65536),
  (("vto_copy_16" : RegionName),65536),
  (("vpow_1" : RegionName),65536),
  (("vmean" : RegionName),256),
  (("vadd_2" : RegionName),256),
  (("vrsqrt" : RegionName),256),
  (("vmul_7" : RegionName),65536),
  (("vmul_8" : RegionName),65536),
  (("vto_copy_17" : RegionName),65536),
  (("vmm_1" : RegionName),524288),
  (("vmm_2" : RegionName),81920),
  (("vto_copy_18" : RegionName),65536),
  (("vpow_2" : RegionName),65536),
  (("vmean_1" : RegionName),256),
  (("vadd_3" : RegionName),256),
  (("vrsqrt_1" : RegionName),256),
  (("vmul_9" : RegionName),65536),
  (("vmul_10" : RegionName),65536),
  (("vto_copy_19" : RegionName),65536),
  (("vmm_3" : RegionName),917504),
  (("vmul_11" : RegionName),65536),
  (("vmul_12" : RegionName),65536),
  (("vsub" : RegionName),65536),
  (("vmul_13" : RegionName),65536),
  (("vmul_14" : RegionName),65536),
  (("vadd_4" : RegionName),65536),
  (("vcat" : RegionName),131072),
  (("vmul_15" : RegionName),8192),
  (("vmul_16" : RegionName),8192),
  (("vsub_1" : RegionName),8192),
  (("vmul_17" : RegionName),8192),
  (("vmul_18" : RegionName),8192),
  (("vadd_5" : RegionName),8192),
  (("vcat_1" : RegionName),16384),
  (("vcat_2" : RegionName),524288),
  (("vcat_3" : RegionName),524288),
  (("vbmm" : RegionName),262144),
  (("vmul_19" : RegionName),262144),
  (("vadd_6" : RegionName),262144),
  (("vto_copy_20" : RegionName),262144),
  (("vsoftmax" : RegionName),262144),
  (("vto_copy_21" : RegionName),262144),
  (("vbmm_1" : RegionName),524288),
  (("vmm_4" : RegionName),131072),
  (("candidate_vmul" : RegionName),131072),
  (("candidate_vmul_1" : RegionName),256),
  (("candidate_vadd" : RegionName),256),
  (("candidate_vmul_2" : RegionName),524288),
  (("candidate_vmul_3" : RegionName),163840),
  (("candidate_vmul_4" : RegionName),256),
  (("candidate_vadd_1" : RegionName),256),
  (("candidate_vmul_5" : RegionName),917504),
  (("candidate_vmul_6" : RegionName),1048576),
  (("candidate_vto_copy" : RegionName),131072),
  (("candidate_vto_copy_1" : RegionName),256),
  (("candidate_vto_copy_2" : RegionName),524288),
  (("candidate_vto_copy_3" : RegionName),163840),
  (("candidate_vto_copy_4" : RegionName),256),
  (("candidate_vto_copy_5" : RegionName),917504),
  (("candidate_vto_copy_6" : RegionName),1048576),
  (("candidate_vmm" : RegionName),65536),
  (("candidate_vto_copy_16" : RegionName),65536),
  (("candidate_vpow_1" : RegionName),65536),
  (("candidate_vmean" : RegionName),256),
  (("candidate_vadd_2" : RegionName),256),
  (("candidate_vrsqrt" : RegionName),256),
  (("candidate_vmul_7" : RegionName),65536),
  (("candidate_vmul_8" : RegionName),65536),
  (("candidate_vto_copy_17" : RegionName),65536),
  (("candidate_vmm_1" : RegionName),524288),
  (("candidate_vmm_2" : RegionName),81920),
  (("candidate_vto_copy_18" : RegionName),65536),
  (("candidate_vpow_2" : RegionName),65536),
  (("candidate_vmean_1" : RegionName),256),
  (("candidate_vadd_3" : RegionName),256),
  (("candidate_vrsqrt_1" : RegionName),256),
  (("candidate_vmul_9" : RegionName),65536),
  (("candidate_vmul_10" : RegionName),65536),
  (("candidate_vto_copy_19" : RegionName),65536),
  (("candidate_vmul_11" : RegionName),65536),
  (("candidate_vmul_12" : RegionName),65536),
  (("candidate_vsub" : RegionName),65536),
  (("candidate_vmul_13" : RegionName),65536),
  (("candidate_vmul_14" : RegionName),65536),
  (("candidate_vadd_4" : RegionName),65536),
  (("candidate_vcat" : RegionName),131072),
  (("candidate_vmul_15" : RegionName),8192),
  (("candidate_vmul_16" : RegionName),8192),
  (("candidate_vsub_1" : RegionName),8192),
  (("candidate_vmul_17" : RegionName),8192),
  (("candidate_vmul_18" : RegionName),8192),
  (("candidate_vadd_5" : RegionName),8192),
  (("candidate_vcat_1" : RegionName),16384),
  (("candidate_vbmm" : RegionName),393216),
  (("candidate_vbmm_1" : RegionName),524288),
  (("candidate_vcat_2" : RegionName),524288),
  (("candidate_vcat_3" : RegionName),524288),
  (("candidate_vto_copy_20" : RegionName),262144),
  (("candidate_vto_copy_21" : RegionName),262144),
  (("candidate_vbmm_2" : RegionName),131072),
  (("candidate_vmul_19" : RegionName),131072),
  (("candidate_vadd_6" : RegionName),128),
  (("candidate_vsub_2" : RegionName),128),
  (("candidate_vgt" : RegionName),16384),
  (("candidate_vmasked_fill_2" : RegionName),131072),
  (("candidate_vsoftmax" : RegionName),131072),
  (("candidate_vto_copy_22" : RegionName),131072),
  (("candidate_vbmm_3" : RegionName),262144),
  (("candidate_vto_copy_23" : RegionName),262144),
  (("candidate_vto_copy_24" : RegionName),262144),
  (("candidate_vbmm_4" : RegionName),131072),
  (("candidate_vmul_20" : RegionName),131072),
  (("candidate_vadd_7" : RegionName),128),
  (("candidate_vsub_3" : RegionName),128),
  (("candidate_vgt_1" : RegionName),16384),
  (("candidate_vmasked_fill_3" : RegionName),131072),
  (("candidate_vsoftmax_1" : RegionName),131072),
  (("candidate_vto_copy_25" : RegionName),131072),
  (("candidate_vbmm_5" : RegionName),262144),
  (("candidate_vcat_4" : RegionName),524288),
  (("candidate_vmm_3" : RegionName),131072)]

def bounds (r : RegionName) : Nat :=
  if r∈io.buffers then (regionSizes.lookup r).getD 0 else 0

theorem bounded_channel (c : IOChannel) (shape : c.shape=[bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j<bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

theorem scratch_shapes :
    io.scratch.all (fun p => decide (p.shape=[bounds p.buf]))=Bool.true := by decide +kernel

theorem bounded : io.InBounds bounds inputVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r missing
    simp only [bounds,if_neg missing]
  · intro i j _
    fin_cases i
    all_goals exact bounded_channel _ (by decide +kernel) j
  · intro o j _
    fin_cases o
    exact bounded_channel _ (by decide +kernel) j
  · intro k j _
    let ch := io.scratch[k]
    have present : ch∈io.scratch := List.getElem_mem k.isLt
    have shaped : ch.shape=[bounds ch.buf] :=
      of_decide_eq_true (List.all_eq_true.mp scratch_shapes ch present)
    exact bounded_channel ch shaped j

def Fits (b : RegionName→Nat) : Prop :=
  ∀ r n, (r,n)∈regionSizes → n≤b r

theorem accepts_capacity :
    regionSizes.all (fun p => decide (p.2≤bounds p.1))=Bool.true := by decide +kernel

theorem witness_fits : Fits bounds := by
  intro r n listed
  exact of_decide_eq_true (List.all_eq_true.mp accepts_capacity (r,n) listed)

#axiomsClean typed
#axiomsClean bounded
#axiomsClean witness_fits
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
