import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Arithmetic

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem constant_row_maximum (n : Nat) (logit : FP.Value .fp32)
    (initial : maximum32 negativeInfinity logit=logit)
    (fixed : maximum32 logit logit=logit) :
    (List.finRange (n+1)).foldl (fun a _=>maximum32 a logit) negativeInfinity=logit := by
  rw [List.finRange_succ,List.foldl_cons,initial]
  exact foldl_fixed _ _ _ (fun _ _=>fixed)

theorem constant_nan_denominator (n : Nat) :
    (List.finRange (n+1)).foldl (fun a _=>FP.add .ieeeValue a nan32) zero32=nan32 := by
  have first : FP.add .ieeeValue zero32 nan32=nan32 := by decide +kernel
  have fixed : FP.add .ieeeValue nan32 nan32=nan32 := by decide +kernel
  rw [List.finRange_succ,List.foldl_cons,first]
  exact foldl_fixed _ _ _ (fun _ _=>fixed)

def sumUnits (n : Nat) (seed : FP.Value .fp32) : FP.Value .fp32 :=
  (List.replicate n one32).foldl (FP.add .ieeeValue) seed

theorem append_units (m n : Nat) (seed : FP.Value .fp32) :
    sumUnits (m+n) seed = sumUnits n (sumUnits m seed) := by
  simp only [sumUnits,List.replicate_add,List.foldl_append]

theorem fold_units {α : Type} (lanes : List α) (seed : FP.Value .fp32) :
    lanes.foldl (fun a _=>FP.add .ieeeValue a one32) seed=sumUnits lanes.length seed := by
  induction lanes generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    rfl

theorem unitsThrough16 : sumUnits 16 zero32 = FP.Value.ofBits .fp32 0x41800000 := by decide +kernel
theorem unitsThrough32 : sumUnits 16 (FP.Value.ofBits .fp32 0x41800000) = FP.Value.ofBits .fp32 0x42000000 := by decide +kernel
theorem unitsThrough48 : sumUnits 16 (FP.Value.ofBits .fp32 0x42000000) = FP.Value.ofBits .fp32 0x42400000 := by decide +kernel
theorem unitsThrough64 : sumUnits 16 (FP.Value.ofBits .fp32 0x42400000) = FP.Value.ofBits .fp32 0x42800000 := by decide +kernel
theorem unitsThrough80 : sumUnits 16 (FP.Value.ofBits .fp32 0x42800000) = FP.Value.ofBits .fp32 0x42a00000 := by decide +kernel
theorem unitsThrough96 : sumUnits 16 (FP.Value.ofBits .fp32 0x42a00000) = FP.Value.ofBits .fp32 0x42c00000 := by decide +kernel
theorem unitsThrough112 : sumUnits 16 (FP.Value.ofBits .fp32 0x42c00000) = FP.Value.ofBits .fp32 0x42e00000 := by decide +kernel
theorem unitsThrough128 : sumUnits 16 (FP.Value.ofBits .fp32 0x42e00000) = FP.Value.ofBits .fp32 0x43000000 := by decide +kernel
theorem unitsThrough144 : sumUnits 16 (FP.Value.ofBits .fp32 0x43000000) = FP.Value.ofBits .fp32 0x43100000 := by decide +kernel
theorem unitsThrough160 : sumUnits 16 (FP.Value.ofBits .fp32 0x43100000) = FP.Value.ofBits .fp32 0x43200000 := by decide +kernel
theorem unitsThrough176 : sumUnits 16 (FP.Value.ofBits .fp32 0x43200000) = FP.Value.ofBits .fp32 0x43300000 := by decide +kernel
theorem unitsThrough192 : sumUnits 16 (FP.Value.ofBits .fp32 0x43300000) = FP.Value.ofBits .fp32 0x43400000 := by decide +kernel
theorem unitsThrough208 : sumUnits 16 (FP.Value.ofBits .fp32 0x43400000) = FP.Value.ofBits .fp32 0x43500000 := by decide +kernel
theorem unitsThrough224 : sumUnits 16 (FP.Value.ofBits .fp32 0x43500000) = FP.Value.ofBits .fp32 0x43600000 := by decide +kernel
theorem unitsThrough240 : sumUnits 16 (FP.Value.ofBits .fp32 0x43600000) = FP.Value.ofBits .fp32 0x43700000 := by decide +kernel
theorem unitsThrough256 : sumUnits 16 (FP.Value.ofBits .fp32 0x43700000) = denominator := by decide +kernel


attribute [local irreducible] sumUnits in
theorem exact_unit_denominator :
    (List.finRange 256).foldl (fun a _=>FP.add .ieeeValue a one32) zero32=denominator := by
  rw [fold_units,List.length_finRange]
  calc
    sumUnits 256 zero32 =
      sumUnits 240 (FP.Value.ofBits .fp32 0x41800000) := by
        rw [show 256=16+240 by rfl,append_units,unitsThrough16]
    _ =
      sumUnits 224 (FP.Value.ofBits .fp32 0x42000000) := by
        rw [show 240=16+224 by rfl,append_units,unitsThrough32]
    _ =
      sumUnits 208 (FP.Value.ofBits .fp32 0x42400000) := by
        rw [show 224=16+208 by rfl,append_units,unitsThrough48]
    _ =
      sumUnits 192 (FP.Value.ofBits .fp32 0x42800000) := by
        rw [show 208=16+192 by rfl,append_units,unitsThrough64]
    _ =
      sumUnits 176 (FP.Value.ofBits .fp32 0x42a00000) := by
        rw [show 192=16+176 by rfl,append_units,unitsThrough80]
    _ =
      sumUnits 160 (FP.Value.ofBits .fp32 0x42c00000) := by
        rw [show 176=16+160 by rfl,append_units,unitsThrough96]
    _ =
      sumUnits 144 (FP.Value.ofBits .fp32 0x42e00000) := by
        rw [show 160=16+144 by rfl,append_units,unitsThrough112]
    _ =
      sumUnits 128 (FP.Value.ofBits .fp32 0x43000000) := by
        rw [show 144=16+128 by rfl,append_units,unitsThrough128]
    _ =
      sumUnits 112 (FP.Value.ofBits .fp32 0x43100000) := by
        rw [show 128=16+112 by rfl,append_units,unitsThrough144]
    _ =
      sumUnits 96 (FP.Value.ofBits .fp32 0x43200000) := by
        rw [show 112=16+96 by rfl,append_units,unitsThrough160]
    _ =
      sumUnits 80 (FP.Value.ofBits .fp32 0x43300000) := by
        rw [show 96=16+80 by rfl,append_units,unitsThrough176]
    _ =
      sumUnits 64 (FP.Value.ofBits .fp32 0x43400000) := by
        rw [show 80=16+64 by rfl,append_units,unitsThrough192]
    _ =
      sumUnits 48 (FP.Value.ofBits .fp32 0x43500000) := by
        rw [show 64=16+48 by rfl,append_units,unitsThrough208]
    _ =
      sumUnits 32 (FP.Value.ofBits .fp32 0x43600000) := by
        rw [show 48=16+32 by rfl,append_units,unitsThrough224]
    _ =
      sumUnits 16 (FP.Value.ofBits .fp32 0x43700000) := by
        rw [show 32=16+16 by rfl,append_units,unitsThrough240]
    _ =
      denominator := unitsThrough256

#axiomsClean constant_row_maximum
#axiomsClean constant_nan_denominator
#axiomsClean exact_unit_denominator
end
end VeriTile.Triton.FP.FA4MLA.Decode
