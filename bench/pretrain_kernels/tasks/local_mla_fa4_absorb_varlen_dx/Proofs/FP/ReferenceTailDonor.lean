import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailDense
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense17
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense18
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense19
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense20
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense21
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense22
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense23
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense24
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense25
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Dense26
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Matrix115
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Matrix131
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Matrix132
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Matrix147
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Matrix91

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceTailDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape.AbsorbDX
open ReferenceTailDense

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

structure Caps (b : RegionName → Nat) : Prop where
  out : 65536≤b "out"
  vto_copy : 131072≤b "vto_copy"
  vto_copy_1 : 256≤b "vto_copy_1"
  vto_copy_2 : 393216≤b "vto_copy_2"
  vto_copy_3 : 294912≤b "vto_copy_3"
  vto_copy_4 : 512≤b "vto_copy_4"
  vto_copy_5 : 1048576≤b "vto_copy_5"
  vto_copy_17 : 8192≤b "vto_copy_17"
  vto_copy_18 : 8192≤b "vto_copy_18"
  vto_copy_20 : 32768≤b "vto_copy_20"
  vrsqrt : 128≤b "vrsqrt"
  vto_copy_22 : 65536≤b "vto_copy_22"
  vrsqrt_1 : 128≤b "vrsqrt_1"
  vcat_8 : 196608≤b "vcat_8"
  vbmm_4 : 131072≤b "vbmm_4"
  vmul_26 : 131072≤b "vmul_26"
  vbmm_6 : 196608≤b "vbmm_6"
  vbmm_7 : 196608≤b "vbmm_7"
  vsum_1 : 8192≤b "vsum_1"
  vmul_27 : 4096≤b "vmul_27"
  vmul_28 : 4096≤b "vmul_28"
  vneg : 4096≤b "vneg"
  vmul_29 : 4096≤b "vmul_29"
  vadd_8 : 4096≤b "vadd_8"
  vmul_30 : 4096≤b "vmul_30"
  vadd_9 : 4096≤b "vadd_9"
  vmul_31 : 32768≤b "vmul_31"
  vmul_32 : 32768≤b "vmul_32"
  vneg_1 : 32768≤b "vneg_1"
  vmul_33 : 32768≤b "vmul_33"
  vadd_10 : 32768≤b "vadd_10"
  vmul_34 : 32768≤b "vmul_34"
  vadd_11 : 32768≤b "vadd_11"
  vslice_backward : 8192≤b "vslice_backward"
  vslice_backward_1 : 8192≤b "vslice_backward_1"
  vadd_12 : 8192≤b "vadd_12"
  vslice_backward_2 : 65536≤b "vslice_backward_2"
  vslice_backward_3 : 65536≤b "vslice_backward_3"
  vadd_13 : 65536≤b "vadd_13"
  vcat_9 : 262144≤b "vcat_9"
  vcat_10 : 196608≤b "vcat_10"
  vmm_6 : 65536≤b "vmm_6"
  vto_copy_28 : 65536≤b "vto_copy_28"
  vmul_35 : 65536≤b "vmul_35"
  vmul_36 : 65536≤b "vmul_36"
  vmul_37 : 65536≤b "vmul_37"
  vsum_2 : 128≤b "vsum_2"
  vpow_5 : 128≤b "vpow_5"
  vmul_38 : 128≤b "vmul_38"
  vmul_39 : 128≤b "vmul_39"
  vdiv_2 : 65536≤b "vdiv_2"
  vpow_6 : 65536≤b "vpow_6"
  vmul_40 : 65536≤b "vmul_40"
  vmul_41 : 65536≤b "vmul_41"
  vadd_14 : 65536≤b "vadd_14"
  vto_copy_29 : 65536≤b "vto_copy_29"
  vcat_11 : 73728≤b "vcat_11"
  vmm_7 : 65536≤b "vmm_7"
  vmm_8 : 32768≤b "vmm_8"
  vto_copy_30 : 32768≤b "vto_copy_30"
  vmul_42 : 32768≤b "vmul_42"
  vmul_43 : 32768≤b "vmul_43"
  vmul_44 : 32768≤b "vmul_44"
  vsum_3 : 128≤b "vsum_3"
  vpow_7 : 128≤b "vpow_7"
  vmul_45 : 128≤b "vmul_45"
  vmul_46 : 128≤b "vmul_46"
  vdiv_3 : 32768≤b "vdiv_3"
  vpow_8 : 32768≤b "vpow_8"
  vmul_47 : 32768≤b "vmul_47"
  vmul_48 : 32768≤b "vmul_48"
  vadd_15 : 32768≤b "vadd_15"
  vto_copy_31 : 32768≤b "vto_copy_31"
  vmm_9 : 65536≤b "vmm_9"
  vadd_16 : 65536≤b "vadd_16"

theorem execute92 (rest : Algebra Word) (sums : HasBf16Sums rest) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage92.surfaceBody s t := by
  simpa only [width92_exact] using
    trace92 rest sums 8192 s b c.vbmm_6 (by decide) c.vsum_1

theorem execute93 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage93.surfaceBody s t := by
  simpa only [width93_exact] using
    trace93 rest 4096 s b c.vsum_1 c.vto_copy_18 (by decide) c.vmul_27

theorem execute94 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage94.surfaceBody s t := by
  simpa only [width94_exact] using
    trace94 rest 4096 s b c.vsum_1 c.vto_copy_17 (by decide) c.vmul_28

theorem execute95 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage95.surfaceBody s t := by
  simpa only [width95_exact] using
    trace95 rest 4096 s b c.vsum_1 (by decide) c.vneg

theorem execute96 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage96.surfaceBody s t := by
  simpa only [width96_exact] using
    trace96 rest 4096 s b c.vneg c.vto_copy_18 (by decide) c.vmul_29

theorem execute97 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage97.surfaceBody s t := by
  simpa only [width97_exact] using
    trace97 rest 4096 s b c.vmul_28 c.vmul_29 (by decide) c.vadd_8

theorem execute98 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage98.surfaceBody s t := by
  simpa only [width98_exact] using
    trace98 rest 4096 s b c.vsum_1 c.vto_copy_17 (by decide) c.vmul_30

theorem execute99 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage99.surfaceBody s t := by
  simpa only [width99_exact] using
    trace99 rest 4096 s b c.vmul_27 c.vmul_30 (by decide) c.vadd_9

theorem execute100 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage100.surfaceBody s t := by
  simpa only [width100_exact] using
    trace100 rest 32768 s b c.vbmm_7 c.vto_copy_18 (by decide) c.vmul_31

theorem execute101 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage101.surfaceBody s t := by
  simpa only [width101_exact] using
    trace101 rest 32768 s b c.vbmm_7 c.vto_copy_17 (by decide) c.vmul_32

theorem execute102 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage102.surfaceBody s t := by
  simpa only [width102_exact] using
    trace102 rest 32768 s b c.vbmm_7 (by decide) c.vneg_1

theorem execute103 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage103.surfaceBody s t := by
  simpa only [width103_exact] using
    trace103 rest 32768 s b c.vneg_1 c.vto_copy_18 (by decide) c.vmul_33

theorem execute104 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage104.surfaceBody s t := by
  simpa only [width104_exact] using
    trace104 rest 32768 s b c.vmul_32 c.vmul_33 (by decide) c.vadd_10

theorem execute105 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage105.surfaceBody s t := by
  simpa only [width105_exact] using
    trace105 rest 32768 s b c.vbmm_7 c.vto_copy_17 (by decide) c.vmul_34

theorem execute106 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage106.surfaceBody s t := by
  simpa only [width106_exact] using
    trace106 rest 32768 s b c.vmul_31 c.vmul_34 (by decide) c.vadd_11

theorem execute107 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage107.surfaceBody s t := by
  simpa only [width107_exact] using
    trace107 rest 8192 s b c.vadd_8 (by decide) c.vslice_backward

theorem execute108 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage108.surfaceBody s t := by
  simpa only [width108_exact] using
    trace108 rest 8192 s b c.vadd_9 (by decide) c.vslice_backward_1

theorem execute109 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage109.surfaceBody s t := by
  simpa only [width109_exact] using
    trace109 rest 8192 s b c.vslice_backward c.vslice_backward_1 (by decide) c.vadd_12

theorem execute110 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage110.surfaceBody s t := by
  simpa only [width110_exact] using
    trace110 rest 65536 s b c.vadd_10 (by decide) c.vslice_backward_2

theorem execute111 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage111.surfaceBody s t := by
  simpa only [width111_exact] using
    trace111 rest 65536 s b c.vadd_11 (by decide) c.vslice_backward_3

theorem execute112 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage112.surfaceBody s t := by
  simpa only [width112_exact] using
    trace112 rest 65536 s b c.vslice_backward_2 c.vslice_backward_3 (by decide) c.vadd_13

theorem execute113 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage113.surfaceBody s t := by
  simpa only [width113_exact] using
    trace113 rest 262144 s b c.vbmm_6 c.vbmm_4 (by decide) c.vcat_9

theorem execute114 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage114.surfaceBody s t := by
  simpa only [width114_exact] using
    trace114 rest 196608 s b c.vbmm_7 c.vadd_13 (by decide) c.vcat_10

theorem execute116 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage116.surfaceBody s t := by
  simpa only [width116_exact] using
    trace116 rest 65536 s b c.vmm_6 (by decide) c.vto_copy_28

theorem execute117 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage117.surfaceBody s t := by
  simpa only [width117_exact] using
    trace117 rest 65536 s b c.vto_copy_28 c.vto_copy_4 (by decide) c.vmul_35

theorem execute118 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage118.surfaceBody s t := by
  simpa only [width118_exact] using
    trace118 rest 65536 s b c.vmul_35 c.vto_copy_22 (by decide) c.vmul_36

theorem execute119 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage119.surfaceBody s t := by
  simpa only [width119_exact] using
    trace119 rest 65536 s b c.vmul_35 c.vrsqrt_1 (by decide) c.vmul_37

theorem execute120 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage120.surfaceBody s t := by
  simpa only [width120_exact] using
    trace120 rest 128 s b c.vmul_36 (by decide) c.vsum_2

theorem execute121 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage121.surfaceBody s t := by
  simpa only [width121_exact] using
    trace121 rest 128 s b c.vrsqrt_1 (by decide) c.vpow_5

theorem execute122 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage122.surfaceBody s t := by
  simpa only [width122_exact] using
    trace122 rest 128 s b c.vsum_2 (by decide) c.vmul_38

theorem execute123 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage123.surfaceBody s t := by
  simpa only [width123_exact] using
    trace123 rest 128 s b c.vmul_38 c.vpow_5 (by decide) c.vmul_39

theorem execute124 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage124.surfaceBody s t := by
  simpa only [width124_exact] using
    trace124 rest 65536 s b c.vmul_39 (by decide) c.vdiv_2

theorem execute125 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage125.surfaceBody s t := by
  simpa only [width125_exact] using
    trace125 rest 65536 s b c.vto_copy_22 (by decide) c.vpow_6

theorem execute126 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage126.surfaceBody s t := by
  simpa only [width126_exact] using
    trace126 rest 65536 s b c.vpow_6 (by decide) c.vmul_40

theorem execute127 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage127.surfaceBody s t := by
  simpa only [width127_exact] using
    trace127 rest 65536 s b c.vdiv_2 c.vmul_40 (by decide) c.vmul_41

theorem execute128 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage128.surfaceBody s t := by
  simpa only [width128_exact] using
    trace128 rest 65536 s b c.vmul_37 c.vmul_41 (by decide) c.vadd_14

theorem execute129 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage129.surfaceBody s t := by
  simpa only [width129_exact] using
    trace129 rest 65536 s b c.vadd_14 (by decide) c.vto_copy_29

theorem execute130 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage130.surfaceBody s t := by
  simpa only [width130_exact] using
    trace130 rest 73728 s b c.vto_copy_29 c.vadd_12 (by decide) c.vcat_11

theorem execute133 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage133.surfaceBody s t := by
  simpa only [width133_exact] using
    trace133 rest 32768 s b c.vmm_8 (by decide) c.vto_copy_30

theorem execute134 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage134.surfaceBody s t := by
  simpa only [width134_exact] using
    trace134 rest 32768 s b c.vto_copy_30 c.vto_copy_1 (by decide) c.vmul_42

theorem execute135 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage135.surfaceBody s t := by
  simpa only [width135_exact] using
    trace135 rest 32768 s b c.vmul_42 c.vto_copy_20 (by decide) c.vmul_43

theorem execute136 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage136.surfaceBody s t := by
  simpa only [width136_exact] using
    trace136 rest 32768 s b c.vmul_42 c.vrsqrt (by decide) c.vmul_44

theorem execute137 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage137.surfaceBody s t := by
  simpa only [width137_exact] using
    trace137 rest 128 s b c.vmul_43 (by decide) c.vsum_3

theorem execute138 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage138.surfaceBody s t := by
  simpa only [width138_exact] using
    trace138 rest 128 s b c.vrsqrt (by decide) c.vpow_7

theorem execute139 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage139.surfaceBody s t := by
  simpa only [width139_exact] using
    trace139 rest 128 s b c.vsum_3 (by decide) c.vmul_45

theorem execute140 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage140.surfaceBody s t := by
  simpa only [width140_exact] using
    trace140 rest 128 s b c.vmul_45 c.vpow_7 (by decide) c.vmul_46

theorem execute141 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage141.surfaceBody s t := by
  simpa only [width141_exact] using
    trace141 rest 32768 s b c.vmul_46 (by decide) c.vdiv_3

theorem execute142 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage142.surfaceBody s t := by
  simpa only [width142_exact] using
    trace142 rest 32768 s b c.vto_copy_20 (by decide) c.vpow_8

theorem execute143 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage143.surfaceBody s t := by
  simpa only [width143_exact] using
    trace143 rest 32768 s b c.vpow_8 (by decide) c.vmul_47

theorem execute144 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage144.surfaceBody s t := by
  simpa only [width144_exact] using
    trace144 rest 32768 s b c.vdiv_3 c.vmul_47 (by decide) c.vmul_48

theorem execute145 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage145.surfaceBody s t := by
  simpa only [width145_exact] using
    trace145 rest 32768 s b c.vmul_44 c.vmul_48 (by decide) c.vadd_15

theorem execute146 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage146.surfaceBody s t := by
  simpa only [width146_exact] using
    trace146 rest 32768 s b c.vadd_15 (by decide) c.vto_copy_31

theorem execute148 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage148.surfaceBody s t := by
  simpa only [width148_exact] using
    trace148 rest 65536 s b c.vmm_7 c.vmm_9 (by decide) c.vadd_16

theorem execute149 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stage149.surfaceBody s t := by
  simpa only [width149_exact] using
    trace149 rest 65536 s b c.vadd_16 (by decide) c.out

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceTailDonor
