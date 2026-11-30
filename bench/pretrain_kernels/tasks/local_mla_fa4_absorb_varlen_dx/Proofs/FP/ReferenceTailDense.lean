import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Source

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceTailDense
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4Shape.AbsorbDX
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 25000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def HasBf16Sums (M : Algebra Word) : Prop :=
  ∀ (p : Option ComputeDType) {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (values : Values Word .bf16 shape),
    M.reduceSumTyped p .bf16 ax keep values =
      (withBf16Sums M).reduceSumTyped p .bf16 ax keep values

def width92 (rows : Nat) : ComputeKernel :=
  let vbmm_6_ptr : RegionName := "vbmm_6"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r92_z = tl.arange($(rows))
    r92_lane = tl.arange($(8))
    r92_value = tl.sum(tl.load($(vbmm_6_ptr) + ((r92_lane[None, :] * $(24576)) + ((r92_z[:, None] % $(64)) * $(128)) + ((r92_z[:, None] / $(64)) % $(128)) + $(16384)), dtype=tl.bfloat16), axis=1)
    r92_value = r92_value.to(tl.bfloat16)
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r92_z, r92_value)
  }

theorem width92_exact : width92 8192=stage92 := rfl

def run92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width92 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rw [sums]
  simp [withBf16Sums, State.setReg, Option.bind, State.scatter_regs]
  try rfl

theorem safe92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_6") (fit : rows≤8192) (out : rows≤b "vsum_1") :
    Safety.traceSafeList (model rest) b (width92 rows).surfaceBody s := by
  simp [width92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  rw [sums]
  simp [withBf16Sums, State.setReg, Option.bind, State.scatter_regs, Safety.safeAddress,
    Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run92 in
theorem trace92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_6") (fit : rows≤8192) (out : rows≤b "vsum_1") :
    ∃ t, Trace (model rest) b (width92 rows).surfaceBody s t := by
  let t := run92 rest sums rows s
  exact ⟨t.val,⟨t.property,safe92 rest sums rows s b src0 fit out⟩⟩

#axiomsClean trace92

def width93 (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_27_ptr : RegionName := "vmul_27"
  triton {
    r93_z = tl.arange($(rows))
    r93_value = (tl.load($(vsum_1_ptr) + ((((r93_z / $(32)) % $(128)) * $(64)) + (r93_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r93_z / $(32)) % $(128)) * $(64)) + (r93_z % $(32))), dtype=tl.bfloat16))
    r93_value = r93_value.to(tl.bfloat16)
    r93_value = tl.broadcast_to(r93_value, [$(rows)])
    tl.store($(vmul_27_ptr) + r93_z, r93_value)
  }

theorem width93_exact : width93 4096=stage93 := rfl

def run93 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width93 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe93 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_18") (fit : rows≤4096) (out : rows≤b "vmul_27") :
    Safety.traceSafeList (model rest) b (width93 rows).surfaceBody s := by
  simp [width93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ src1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run93 in
theorem trace93 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_18") (fit : rows≤4096) (out : rows≤b "vmul_27") :
    ∃ t, Trace (model rest) b (width93 rows).surfaceBody s t := by
  let t := run93 rest rows s
  exact ⟨t.val,⟨t.property,safe93 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace93

def width94 (rows : Nat) : ComputeKernel :=
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_28_ptr : RegionName := "vmul_28"
  triton {
    r94_z = tl.arange($(rows))
    r94_value = (tl.load($(vsum_1_ptr) + ((((r94_z / $(32)) % $(128)) * $(64)) + (r94_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r94_z / $(32)) % $(128)) * $(64)) + (r94_z % $(32))), dtype=tl.bfloat16))
    r94_value = r94_value.to(tl.bfloat16)
    r94_value = tl.broadcast_to(r94_value, [$(rows)])
    tl.store($(vmul_28_ptr) + r94_z, r94_value)
  }

theorem width94_exact : width94 4096=stage94 := rfl

def run94 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width94 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe94 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_17") (fit : rows≤4096) (out : rows≤b "vmul_28") :
    Safety.traceSafeList (model rest) b (width94 rows).surfaceBody s := by
  simp [width94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ src1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run94 in
theorem trace94 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_17") (fit : rows≤4096) (out : rows≤b "vmul_28") :
    ∃ t, Trace (model rest) b (width94 rows).surfaceBody s t := by
  let t := run94 rest rows s
  exact ⟨t.val,⟨t.property,safe94 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace94

def width95 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = -tl.load($(vsum_1_ptr) + ((((r95_z / $(32)) % $(128)) * $(64)) + (r95_z % $(32))), dtype=tl.bfloat16)
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(vneg_ptr) + r95_z, r95_value)
  }

theorem width95_exact : width95 4096=stage95 := rfl

def run95 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width95 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (fit : rows≤4096) (out : rows≤b "vneg") :
    Safety.traceSafeList (model rest) b (width95 rows).surfaceBody s := by
  simp [width95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run95 in
theorem trace95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (fit : rows≤4096) (out : rows≤b "vneg") :
    ∃ t, Trace (model rest) b (width95 rows).surfaceBody s t := by
  let t := run95 rest rows s
  exact ⟨t.val,⟨t.property,safe95 rest rows s b src0 fit out⟩⟩

#axiomsClean trace95

def width96 (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vneg_ptr : RegionName := "vneg"
  let vmul_29_ptr : RegionName := "vmul_29"
  triton {
    r96_z = tl.arange($(rows))
    r96_value = (tl.load($(vneg_ptr) + ((((r96_z / $(32)) % $(128)) * $(32)) + (r96_z % $(32))), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r96_z / $(32)) % $(128)) * $(64)) + (r96_z % $(32))), dtype=tl.bfloat16))
    r96_value = r96_value.to(tl.bfloat16)
    r96_value = tl.broadcast_to(r96_value, [$(rows)])
    tl.store($(vmul_29_ptr) + r96_z, r96_value)
  }

theorem width96_exact : width96 4096=stage96 := rfl

def run96 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width96 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe96 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vneg") (src1 : 8192≤b "vto_copy_18") (fit : rows≤4096) (out : rows≤b "vmul_29") :
    Safety.traceSafeList (model rest) b (width96 rows).surfaceBody s := by
  simp [width96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ src1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run96 in
theorem trace96 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vneg") (src1 : 8192≤b "vto_copy_18") (fit : rows≤4096) (out : rows≤b "vmul_29") :
    ∃ t, Trace (model rest) b (width96 rows).surfaceBody s t := by
  let t := run96 rest rows s
  exact ⟨t.val,⟨t.property,safe96 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace96

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceTailDense
