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

def width123 (rows : Nat) : ComputeKernel :=
  let vpow_5_ptr : RegionName := "vpow_5"
  let vmul_38_ptr : RegionName := "vmul_38"
  let vmul_39_ptr : RegionName := "vmul_39"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = (tl.load($(vmul_38_ptr) + r123_z, dtype=tl.float32) * tl.load($(vpow_5_ptr) + r123_z, dtype=tl.float32))
    r123_value = r123_value.to(tl.float32)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(vmul_39_ptr) + r123_z, r123_value)
  }

theorem width123_exact : width123 128=stage123 := rfl

def run123 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width123 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe123 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "vmul_38") (src1 : 128≤b "vpow_5") (fit : rows≤128) (out : rows≤b "vmul_39") :
    Safety.traceSafeList (model rest) b (width123 rows).surfaceBody s := by
  simp [width123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run123 in
theorem trace123 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "vmul_38") (src1 : 128≤b "vpow_5") (fit : rows≤128) (out : rows≤b "vmul_39") :
    ∃ t, Trace (model rest) b (width123 rows).surfaceBody s t := by
  let t := run123 rest rows s
  exact ⟨t.val,⟨t.property,safe123 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace123

def width124 (rows : Nat) : ComputeKernel :=
  let vmul_39_ptr : RegionName := "vmul_39"
  let vdiv_2_ptr : RegionName := "vdiv_2"
  triton {
    r124_z = tl.arange($(rows))
    r124_value = (tl.load($(vmul_39_ptr) + ((r124_z / $(256)) % $(128)), dtype=tl.float32) / 256.0)
    r124_value = r124_value.to(tl.float32)
    r124_value = tl.broadcast_to(r124_value, [$(rows)])
    tl.store($(vdiv_2_ptr) + r124_z, r124_value)
  }

theorem width124_exact : width124 32768=stage124 := rfl

def run124 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width124 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe124 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "vmul_39") (fit : rows≤32768) (out : rows≤b "vdiv_2") :
    Safety.traceSafeList (model rest) b (width124 rows).surfaceBody s := by
  simp [width124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run124 in
theorem trace124 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "vmul_39") (fit : rows≤32768) (out : rows≤b "vdiv_2") :
    ∃ t, Trace (model rest) b (width124 rows).surfaceBody s t := by
  let t := run124 rest rows s
  exact ⟨t.val,⟨t.property,safe124 rest rows s b src0 fit out⟩⟩

#axiomsClean trace124

def width125 (rows : Nat) : ComputeKernel :=
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vpow_6_ptr : RegionName := "vpow_6"
  triton {
    r125_z = tl.arange($(rows))
    r125_value = ((tl.load($(vto_copy_22_ptr) + ((((r125_z / $(256)) % $(128)) * $(256)) + (r125_z % $(256))), dtype=tl.float32)))
    r125_value = r125_value.to(tl.float32)
    r125_value = tl.broadcast_to(r125_value, [$(rows)])
    tl.store($(vpow_6_ptr) + r125_z, r125_value)
  }

theorem width125_exact : width125 32768=stage125 := rfl

def run125 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width125 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe125 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_22") (fit : rows≤32768) (out : rows≤b "vpow_6") :
    Safety.traceSafeList (model rest) b (width125 rows).surfaceBody s := by
  simp [width125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run125 in
theorem trace125 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vto_copy_22") (fit : rows≤32768) (out : rows≤b "vpow_6") :
    ∃ t, Trace (model rest) b (width125 rows).surfaceBody s t := by
  let t := run125 rest rows s
  exact ⟨t.val,⟨t.property,safe125 rest rows s b src0 fit out⟩⟩

#axiomsClean trace125

def width126 (rows : Nat) : ComputeKernel :=
  let vpow_6_ptr : RegionName := "vpow_6"
  let vmul_40_ptr : RegionName := "vmul_40"
  triton {
    r126_z = tl.arange($(rows))
    r126_value = (tl.load($(vpow_6_ptr) + ((((r126_z / $(256)) % $(128)) * $(256)) + (r126_z % $(256))), dtype=tl.float32) * 2.0)
    r126_value = r126_value.to(tl.float32)
    r126_value = tl.broadcast_to(r126_value, [$(rows)])
    tl.store($(vmul_40_ptr) + r126_z, r126_value)
  }

theorem width126_exact : width126 32768=stage126 := rfl

def run126 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width126 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe126 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vpow_6") (fit : rows≤32768) (out : rows≤b "vmul_40") :
    Safety.traceSafeList (model rest) b (width126 rows).surfaceBody s := by
  simp [width126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run126 in
theorem trace126 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vpow_6") (fit : rows≤32768) (out : rows≤b "vmul_40") :
    ∃ t, Trace (model rest) b (width126 rows).surfaceBody s t := by
  let t := run126 rest rows s
  exact ⟨t.val,⟨t.property,safe126 rest rows s b src0 fit out⟩⟩

#axiomsClean trace126

def width127 (rows : Nat) : ComputeKernel :=
  let vdiv_2_ptr : RegionName := "vdiv_2"
  let vmul_40_ptr : RegionName := "vmul_40"
  let vmul_41_ptr : RegionName := "vmul_41"
  triton {
    r127_z = tl.arange($(rows))
    r127_value = (tl.load($(vdiv_2_ptr) + ((((r127_z / $(256)) % $(128)) * $(256)) + (r127_z % $(256))), dtype=tl.float32) * tl.load($(vmul_40_ptr) + ((((r127_z / $(256)) % $(128)) * $(256)) + (r127_z % $(256))), dtype=tl.float32))
    r127_value = r127_value.to(tl.float32)
    r127_value = tl.broadcast_to(r127_value, [$(rows)])
    tl.store($(vmul_41_ptr) + r127_z, r127_value)
  }

theorem width127_exact : width127 32768=stage127 := rfl

def run127 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width127 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safe127 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vdiv_2") (src1 : 32768≤b "vmul_40") (fit : rows≤32768) (out : rows≤b "vmul_41") :
    Safety.traceSafeList (model rest) b (width127 rows).surfaceBody s := by
  simp [width127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] run127 in
theorem trace127 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "vdiv_2") (src1 : 32768≤b "vmul_40") (fit : rows≤32768) (out : rows≤b "vmul_41") :
    ∃ t, Trace (model rest) b (width127 rows).surfaceBody s t := by
  let t := run127 rest rows s
  exact ⟨t.val,⟨t.property,safe127 rest rows s b src0 src1 fit out⟩⟩

#axiomsClean trace127

end
end VeriTile.Triton.FP.FA4Shape.NonabsorbDX
