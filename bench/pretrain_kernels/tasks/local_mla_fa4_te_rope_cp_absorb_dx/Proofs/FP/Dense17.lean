import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4Shape.AbsorbDX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 25000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def width97 (rows : Nat) : ComputeKernel :=
  let vmul_28_ptr : RegionName := "vmul_28"
  let vmul_29_ptr : RegionName := "vmul_29"
  let vadd_8_ptr : RegionName := "vadd_8"
  triton {
    r97_z = tl.arange($(rows))
    r97_value = (tl.load($(vmul_28_ptr) + ((((r97_z / $(32)) % $(128)) * $(32)) + (r97_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_29_ptr) + ((((r97_z / $(32)) % $(128)) * $(32)) + (r97_z % $(32))), dtype=tl.bfloat16))
    r97_value = r97_value.to(tl.bfloat16)
    r97_value = tl.broadcast_to(r97_value, [$(rows)])
    tl.store($(vadd_8_ptr) + r97_z, r97_value)
  }

theorem width97_exact : width97 4096=stage97 := rfl

def run97 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width97 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe97 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vmul_28") (src1 : 4096≤b "vmul_29") (fit : rows≤4096) (out : rows≤b "vadd_8") :
    Safety.traceSafeList (model rest) b (width97 rows).surfaceBody s := by
  simp [width97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run97 in
theorem trace97 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vmul_28") (src1 : 4096≤b "vmul_29") (fit : rows≤4096) (out : rows≤b "vadd_8") :
    ∃ t, Trace (model rest) b (width97 rows).surfaceBody s t := by
  let t := run97 rest rows s
  exact ⟨t.val,⟨t.property,safe97 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace97

def width98 (rows : Nat) : ComputeKernel :=
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_30_ptr : RegionName := "vmul_30"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = (tl.load($(vsum_1_ptr) + ((((r98_z / $(32)) % $(128)) * $(64)) + (r98_z % $(32))), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r98_z / $(32)) % $(128)) * $(64)) + (r98_z % $(32))), dtype=tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(vmul_30_ptr) + r98_z, r98_value)
  }

theorem width98_exact : width98 4096=stage98 := rfl

def run98 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width98 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe98 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_17") (fit : rows≤4096) (out : rows≤b "vmul_30") :
    Safety.traceSafeList (model rest) b (width98 rows).surfaceBody s := by
  simp [width98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run98 in
theorem trace98 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vsum_1") (src1 : 8192≤b "vto_copy_17") (fit : rows≤4096) (out : rows≤b "vmul_30") :
    ∃ t, Trace (model rest) b (width98 rows).surfaceBody s t := by
  let t := run98 rest rows s
  exact ⟨t.val,⟨t.property,safe98 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace98

def width99 (rows : Nat) : ComputeKernel :=
  let vmul_27_ptr : RegionName := "vmul_27"
  let vmul_30_ptr : RegionName := "vmul_30"
  let vadd_9_ptr : RegionName := "vadd_9"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = (tl.load($(vmul_27_ptr) + ((((r99_z / $(32)) % $(128)) * $(32)) + (r99_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_30_ptr) + ((((r99_z / $(32)) % $(128)) * $(32)) + (r99_z % $(32))), dtype=tl.bfloat16))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(vadd_9_ptr) + r99_z, r99_value)
  }

theorem width99_exact : width99 4096=stage99 := rfl

def run99 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width99 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe99 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vmul_27") (src1 : 4096≤b "vmul_30") (fit : rows≤4096) (out : rows≤b "vadd_9") :
    Safety.traceSafeList (model rest) b (width99 rows).surfaceBody s := by
  simp [width99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run99 in
theorem trace99 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 4096≤b "vmul_27") (src1 : 4096≤b "vmul_30") (fit : rows≤4096) (out : rows≤b "vadd_9") :
    ∃ t, Trace (model rest) b (width99 rows).surfaceBody s t := by
  let t := run99 rest rows s
  exact ⟨t.val,⟨t.property,safe99 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace99

def width100 (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vbmm_7_ptr : RegionName := "vbmm_7"
  let vmul_31_ptr : RegionName := "vmul_31"
  triton {
    r100_z = tl.arange($(rows))
    r100_value = (tl.load($(vbmm_7_ptr) + ((((r100_z / $(4096)) % $(8)) * $(24576)) + (((r100_z / $(32)) % $(128)) * $(192)) + (r100_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r100_z / $(32)) % $(128)) * $(64)) + (r100_z % $(32))), dtype=tl.bfloat16))
    r100_value = r100_value.to(tl.bfloat16)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(vmul_31_ptr) + r100_z, r100_value)
  }

theorem width100_exact : width100 32768=stage100 := rfl

def run100 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width100 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe100 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_7") (src1 : 8192≤b "vto_copy_18") (fit : rows≤32768) (out : rows≤b "vmul_31") :
    Safety.traceSafeList (model rest) b (width100 rows).surfaceBody s := by
  simp [width100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run100 in
theorem trace100 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_7") (src1 : 8192≤b "vto_copy_18") (fit : rows≤32768) (out : rows≤b "vmul_31") :
    ∃ t, Trace (model rest) b (width100 rows).surfaceBody s t := by
  let t := run100 rest rows s
  exact ⟨t.val,⟨t.property,safe100 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace100

def width101 (rows : Nat) : ComputeKernel :=
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vbmm_7_ptr : RegionName := "vbmm_7"
  let vmul_32_ptr : RegionName := "vmul_32"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = (tl.load($(vbmm_7_ptr) + ((((r101_z / $(4096)) % $(8)) * $(24576)) + (((r101_z / $(32)) % $(128)) * $(192)) + (r101_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r101_z / $(32)) % $(128)) * $(64)) + (r101_z % $(32))), dtype=tl.bfloat16))
    r101_value = r101_value.to(tl.bfloat16)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(vmul_32_ptr) + r101_z, r101_value)
  }

theorem width101_exact : width101 32768=stage101 := rfl

def run101 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width101 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_7") (src1 : 8192≤b "vto_copy_17") (fit : rows≤32768) (out : rows≤b "vmul_32") :
    Safety.traceSafeList (model rest) b (width101 rows).surfaceBody s := by
  simp [width101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run101 in
theorem trace101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 196608≤b "vbmm_7") (src1 : 8192≤b "vto_copy_17") (fit : rows≤32768) (out : rows≤b "vmul_32") :
    ∃ t, Trace (model rest) b (width101 rows).surfaceBody s t := by
  let t := run101 rest rows s
  exact ⟨t.val,⟨t.property,safe101 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace101

end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
