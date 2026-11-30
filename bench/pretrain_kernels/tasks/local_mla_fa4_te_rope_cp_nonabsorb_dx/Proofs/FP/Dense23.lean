import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4Shape.NonabsorbDX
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

def width128 (rows : Nat) : ComputeKernel :=
  let vmul_37_ptr : RegionName := "vmul_37"
  let vmul_41_ptr : RegionName := "vmul_41"
  let vadd_14_ptr : RegionName := "vadd_14"
  triton {
    r128_z = tl.arange($(rows))
    r128_value = (tl.load($(vmul_37_ptr) + ((((r128_z / $(256)) % $(128)) * $(256)) + (r128_z % $(256))), dtype=tl.float32) + tl.load($(vmul_41_ptr) + ((((r128_z / $(256)) % $(128)) * $(256)) + (r128_z % $(256))), dtype=tl.float32))
    r128_value = r128_value.to(tl.float32)
    r128_value = tl.broadcast_to(r128_value, [$(rows)])
    tl.store($(vadd_14_ptr) + r128_z, r128_value)
  }

theorem width128_exact : width128 32768=stage128 := rfl

def run128 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width128 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe128 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vmul_37") (src1 : 32768≤b "vmul_41") (fit : rows≤32768) (out : rows≤b "vadd_14") :
    Safety.traceSafeList (model rest) b (width128 rows).surfaceBody s := by
  simp [width128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run128 in
theorem trace128 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vmul_37") (src1 : 32768≤b "vmul_41") (fit : rows≤32768) (out : rows≤b "vadd_14") :
    ∃ t, Trace (model rest) b (width128 rows).surfaceBody s t := by
  let t := run128 rest rows s
  exact ⟨t.val,⟨t.property,safe128 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace128

def width129 (rows : Nat) : ComputeKernel :=
  let vadd_14_ptr : RegionName := "vadd_14"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  triton {
    r129_z = tl.arange($(rows))
    r129_value = tl.load($(vadd_14_ptr) + ((((r129_z / $(256)) % $(128)) * $(256)) + (r129_z % $(256))), dtype=tl.float32)
    r129_value = r129_value.to(tl.bfloat16)
    r129_value = tl.broadcast_to(r129_value, [$(rows)])
    tl.store($(vto_copy_29_ptr) + r129_z, r129_value)
  }

theorem width129_exact : width129 32768=stage129 := rfl

def run129 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width129 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe129 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vadd_14") (fit : rows≤32768) (out : rows≤b "vto_copy_29") :
    Safety.traceSafeList (model rest) b (width129 rows).surfaceBody s := by
  simp [width129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run129 in
theorem trace129 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vadd_14") (fit : rows≤32768) (out : rows≤b "vto_copy_29") :
    ∃ t, Trace (model rest) b (width129 rows).surfaceBody s t := by
  let t := run129 rest rows s
  exact ⟨t.val,⟨t.property,safe129 rest rows s b src0 fit out⟩⟩

#axiomsClean trace129

def width130 (rows : Nat) : ComputeKernel :=
  let vadd_12_ptr : RegionName := "vadd_12"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  let vcat_11_ptr : RegionName := "vcat_11"
  triton {
    r130_z = tl.arange($(rows))
    r130_value = tl.where((r130_z % $(320)) < $(256), tl.load($(vto_copy_29_ptr) + ((((r130_z / $(320)) % $(128)) * $(256)) + (((r130_z % $(320)) - $(0)) % $(256))), dtype=tl.bfloat16), tl.load($(vadd_12_ptr) + ((((((((r130_z / $(320)) % $(128)) * $(64)) + ((r130_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r130_z / $(320)) % $(128)) * $(64)) + ((r130_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r130_value = r130_value.to(tl.bfloat16)
    r130_value = tl.broadcast_to(r130_value, [$(rows)])
    tl.store($(vcat_11_ptr) + r130_z, r130_value)
  }

theorem width130_exact : width130 40960=stage130 := rfl

def run130 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width130 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe130 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_29") (src1 : 8192≤b "vadd_12") (fit : rows≤40960) (out : rows≤b "vcat_11") :
    Safety.traceSafeList (model rest) b (width130 rows).surfaceBody s := by
  simp [width130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run130 in
theorem trace130 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_29") (src1 : 8192≤b "vadd_12") (fit : rows≤40960) (out : rows≤b "vcat_11") :
    ∃ t, Trace (model rest) b (width130 rows).surfaceBody s t := by
  let t := run130 rest rows s
  exact ⟨t.val,⟨t.property,safe130 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace130

def width133 (rows : Nat) : ComputeKernel :=
  let vmm_8_ptr : RegionName := "vmm_8"
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  triton {
    r133_z = tl.arange($(rows))
    r133_value = tl.load($(vmm_8_ptr) + ((((r133_z / $(256)) % $(128)) * $(256)) + (r133_z % $(256))), dtype=tl.bfloat16)
    r133_value = r133_value.to(tl.float32)
    r133_value = tl.broadcast_to(r133_value, [$(rows)])
    tl.store($(vto_copy_30_ptr) + r133_z, r133_value)
  }

theorem width133_exact : width133 32768=stage133 := rfl

def run133 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width133 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe133 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vmm_8") (fit : rows≤32768) (out : rows≤b "vto_copy_30") :
    Safety.traceSafeList (model rest) b (width133 rows).surfaceBody s := by
  simp [width133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run133 in
theorem trace133 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vmm_8") (fit : rows≤32768) (out : rows≤b "vto_copy_30") :
    ∃ t, Trace (model rest) b (width133 rows).surfaceBody s t := by
  let t := run133 rest rows s
  exact ⟨t.val,⟨t.property,safe133 rest rows s b src0 fit out⟩⟩

#axiomsClean trace133

def width134 (rows : Nat) : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  let vmul_42_ptr : RegionName := "vmul_42"
  triton {
    r134_z = tl.arange($(rows))
    r134_value = (tl.load($(vto_copy_30_ptr) + ((((r134_z / $(256)) % $(128)) * $(256)) + (r134_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(vto_copy_1_ptr) + (r134_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r134_value = r134_value.to(tl.float32)
    r134_value = tl.broadcast_to(r134_value, [$(rows)])
    tl.store($(vmul_42_ptr) + r134_z, r134_value)
  }

theorem width134_exact : width134 32768=stage134 := rfl

def run134 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width134 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe134 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_30") (src1 : 256≤b "vto_copy_1") (fit : rows≤32768) (out : rows≤b "vmul_42") :
    Safety.traceSafeList (model rest) b (width134 rows).surfaceBody s := by
  simp [width134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run134 in
theorem trace134 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_30") (src1 : 256≤b "vto_copy_1") (fit : rows≤32768) (out : rows≤b "vmul_42") :
    ∃ t, Trace (model rest) b (width134 rows).surfaceBody s t := by
  let t := run134 rest rows s
  exact ⟨t.val,⟨t.property,safe134 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace134

end
end VeriTile.Triton.FP.FA4Shape.NonabsorbDX
