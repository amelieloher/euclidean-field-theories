module

public import YMFlow.M456.Proofs.QuadTransfer.Core
import YMFlow.Lib.Misc.Misc14

/-!
# l.quadtransfer: polynomial bounds in `R`

`PB k f`: `0 ≤ f(R) ≤ C(1+R)^k` for all `R`. All the constants of the estimates are of this form. The degree `k` is
explicit, so that it does not depend on the constants (`ς` is chosen before them); it is not optimal.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks card_boxLinks_le)

open YMFlow

/-- `0 ≤ f(R) ≤ C(1+R)^k`. -/
def PB (k : ℕ) (f : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 0 ≤ f R ∧ f R ≤ C * (1 + (R : ℝ)) ^ k

theorem PB.const {c : ℝ} (hc : 0 ≤ c) : PB 0 fun _ => c := ⟨c, hc, fun R => ⟨hc, by simp⟩⟩

theorem PB.id : PB 1 fun R => (R : ℝ) :=
  ⟨1, zero_le_one, fun R => ⟨Nat.cast_nonneg R, by simp⟩⟩

theorem PB.add {k l : ℕ} {f g : ℕ → ℝ} (hf : PB k f) (hg : PB l g) : PB (k + l) fun R => f R + g R := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun R => ⟨add_nonneg (h R).1 (h' R).1, ?_⟩⟩
  have h1 : (1 + (R : ℝ)) ^ k ≤ (1 + (R : ℝ)) ^ (k + l) := pow_le_pow_right₀ (Lib.Misc.one_le_one_add R) (by omega)
  have h2 : (1 + (R : ℝ)) ^ l ≤ (1 + (R : ℝ)) ^ (k + l) := pow_le_pow_right₀ (Lib.Misc.one_le_one_add R) (by omega)
  calc _ ≤ C * (1 + (R : ℝ)) ^ k + D * (1 + (R : ℝ)) ^ l := add_le_add (h R).2 (h' R).2
    _ ≤ C * (1 + (R : ℝ)) ^ (k + l) + D * (1 + (R : ℝ)) ^ (k + l) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = _ := by ring

theorem PB.mul {k l : ℕ} {f g : ℕ → ℝ} (hf : PB k f) (hg : PB l g) : PB (k + l) fun R => f R * g R := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun R => ⟨mul_nonneg (h R).1 (h' R).1, ?_⟩⟩
  calc _ ≤ (C * (1 + (R : ℝ)) ^ k) * (D * (1 + (R : ℝ)) ^ l) :=
        mul_le_mul (h R).2 (h' R).2 (h' R).1 ((h R).1.trans (h R).2)
    _ = _ := by ring

theorem PB.pow {k : ℕ} {f : ℕ → ℝ} (hf : PB k f) (n : ℕ) : PB (k * n) fun R => f R ^ n := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C ^ n, pow_nonneg hC n, fun R => ⟨pow_nonneg (h R).1 n, by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (h R).1 (h R).2 n⟩⟩

theorem PB.mono {k : ℕ} {f g : ℕ → ℝ} (hg : PB k g) (h0 : ∀ R, 0 ≤ f R) (h : ∀ R, f R ≤ g R) : PB k f := by
  obtain ⟨C, hC, h'⟩ := hg
  exact ⟨C, hC, fun R => ⟨h0 R, (h R).trans (h' R).2⟩⟩

theorem PB.congr {k : ℕ} {f g : ℕ → ℝ} (hg : PB k g) (h : ∀ R, f R = g R) : PB k f := by
  rwa [show f = g from funext h]

variable (N : ℕ)

theorem pb_box : PB 4 fun R => ((boxLinks R).card : ℝ) :=
  (((PB.const (by norm_num : (0 : ℝ) ≤ 4)).mul
    ((((PB.const (by norm_num : (0 : ℝ) ≤ 2)).mul PB.id).add (PB.const zero_le_one)).pow 4))).mono
    (fun _ => Nat.cast_nonneg _) fun R => card_boxLinks_le R

theorem pb_bI : PB 4 fun R => ((bI N R).card : ℝ) :=
  (pb_box.mul (PB.const (Nat.cast_nonneg (Fintype.card (LieIdx N))))).congr fun R => by
    rw [card_bI]; push_cast; ring

theorem pb_16 : PB 1 fun R => 16 * (R : ℝ) := (PB.const (by norm_num)).mul PB.id

theorem pb_4 : PB 1 fun R => 4 * (R : ℝ) := (PB.const (by norm_num)).mul PB.id

theorem pb_len : PB 4 fun R => ((2 * (boxLinks R).card + 4 : ℕ) : ℝ) :=
  (((PB.const (by norm_num : (0 : ℝ) ≤ 2)).mul pb_box).add (PB.const (by norm_num : (0 : ℝ) ≤ 4))).congr
    fun R => by push_cast; ring

theorem pb_cS : PB 1 fun R => cS N R :=
  (PB.const (cK0_nonneg N)).mul (pb_4.mul
    ((PB.const (by positivity : 0 ≤ 1 / (N : ℝ))).mul (PB.const (cB_nonneg N))))

theorem pb_cD : PB 5 fun R => cD N R :=
  ((PB.const (cK0_nonneg N)).mul ((PB.const (cU_nonneg N)).mul pb_len)).mul (pb_4.mul
    ((PB.const (by positivity : 0 ≤ 1 / (N : ℝ))).mul (PB.const (cB_nonneg N))))

theorem pb_cD2 : PB 9 fun R => cD2 N R :=
  ((PB.const (cK0_nonneg N)).mul (((PB.const (cU_nonneg N)).mul pb_len).pow 2)).mul (pb_4.mul
    ((PB.const (by positivity : 0 ≤ 1 / (N : ℝ))).mul (PB.const (cB_nonneg N))))

section Bounds

variable {N} {M : ℕ → ℝ} (hM : PB 2 M)

include hM

theorem pb_cE : PB 26 fun R => cE N R (M R) :=
  (hM.mul ((pb_bI N).mul (pb_cD2 N))).add ((PB.const (cQ_nonneg N)).mul (hM.mul ((pb_bI N).mul (pb_cD N))))

theorem pb_cCov : PB 104 fun R => cCov N R (M R) :=
  ((((PB.const (by norm_num : (0 : ℝ) ≤ 2)).mul
      ((hM.mul ((pb_bI N).mul (pb_cD N))).mul ((pb_bI N).mul (pb_cD N)))).add
    ((pb_cE hM).mul ((pb_bI N).mul (pb_cS N)))).mul (pb_cE hM)).add
  ((PB.const (by positivity : 0 ≤ (N : ℝ) ^ 2 / 2)).mul
    (((hM.mul ((pb_bI N).mul (pb_cD N))).pow 2).mul ((pb_bI N).mul (pb_cS N))))

theorem pb_kA {CK : ℝ} (hCK : 0 ≤ CK) : PB 24 fun R => kA N R CK (M R) :=
  (PB.const hCK).mul (hM.mul ((pb_bI N).mul ((hM.mul ((pb_bI N).mul (pb_cD N))).add
    (hM.mul ((pb_bI N).mul pb_16)))))

theorem pb_kB : PB 22 fun R => kB N R (M R) :=
  ((PB.const (Nat.cast_nonneg (Fintype.card (LieIdx N)))).mul (hM.mul ((pb_bI N).mul (pb_cD N)))).pow 2

theorem pb_bco {CK : ℝ} (hCK : 0 ≤ CK) : PB 22 fun R => bco N R CK (M R) :=
  (pb_bI N).mul ((pb_bI N).mul ((PB.const hCK).mul (((pb_bI N).mul (hM.mul pb_16)).mul
    ((pb_bI N).mul (hM.mul pb_16)))))

theorem pb_bHess {CK Bz : ℝ} (hCK : 0 ≤ CK) (hBz : 0 ≤ Bz) {b bm : ℕ → ℝ} (hb : PB 1 b) (hbm : PB 1 bm) :
    PB 85 fun R => bHess N R CK (M R) Bz (b R) (bm R) :=
  have hS : PB 5 fun R => ((bI N R).card : ℝ) * (4 * R * Bz) := (pb_bI N).mul (pb_4.mul (PB.const hBz))
  ((pb_kA hM hCK).mul (((pb_bI N).mul ((pb_bI N).mul (pb_4.mul hb))).mul (hS.mul hS))).add
    ((pb_kB hM).mul ((pb_box.mul (pb_box.mul hbm)).mul (hS.mul hS)))

theorem pb_bGG {bg : ℕ → ℝ} (hbg : PB 14 bg) : PB 64 fun R => bGG N R (M R) (bg R) :=
  ((pb_bI N).mul (pb_bI N)).mul (((pb_bI N).mul (pb_bI N)).mul ((hM.mul hM).mul
    ((((pb_cD N).mul (pb_cD N)).mul hbg).add (((pb_bI N).mul (pb_16.mul pb_16)).mul hbg))))

omit hM in
theorem pb_bgam {b : ℕ → ℝ} (hb : PB 1 b) : PB 14 fun R => bgam N R (b R) :=
  pb_box.mul ((PB.const (Nat.cast_nonneg (Fintype.card (LieIdx N)))).mul (((pb_cD N).mul (pb_4.mul hb)).add
    (pb_16.mul (pb_4.mul hb))))

omit hM in
theorem pb_bmgam {b : ℕ → ℝ} (hb : PB 1 b) : PB 12 fun R => bmgam N R (b R) :=
  pb_box.mul ((PB.const (Nat.cast_nonneg (Fintype.card (LieIdx N)))).mul (((pb_cD N).mul hb).add
    ((PB.const (by norm_num)).mul (pb_4.mul hb))))

theorem pb_eMom {CK E : ℝ} (hCK : 0 ≤ CK) (hE : 0 ≤ E) : PB 32 fun R => eMom N R CK (M R) E :=
  (pb_bI N).mul ((pb_bI N).mul ((pb_bco hM hCK).mul ((pb_4.mul pb_4).mul (PB.const hE))))

theorem pb_eCross {Bz E : ℝ} (hBz : 0 ≤ Bz) (hE : 0 ≤ E) {g : ℕ → ℝ} (hg : PB 12 g) :
    PB 29 fun R => eCross N R (M R) Bz (g R) E :=
  have hd := PB.const (Nat.cast_nonneg (α := ℝ) (Fintype.card (LieIdx N)))
  (((hd.mul pb_box).pow 2).mul hd).mul (hM.mul ((((PB.const hBz).mul (pb_4.mul (PB.const hBz))).mul hg).add
    ((pb_box.mul (hd.mul ((PB.const (by norm_num)).mul PB.id))).mul (pb_4.mul (PB.const hE)))))

/-- **The error of `core` is polynomial in `R`, of a degree which does not depend on the constants.** -/
theorem pb_eCore {CK Bz E : ℝ} (hCK : 0 ≤ CK) (hBz : 0 ≤ Bz) (hE : 0 ≤ E) {b bm : ℕ → ℝ} (hb : PB 1 b)
    (hbm : PB 1 bm) : PB 319 fun R => eCore N R CK (M R) Bz (b R) (bm R) E 1 :=
  have hV : 0 ≤ eVar N Bz E := by unfold eVar; positivity
  (((PB.const hV).add ((PB.const (by norm_num)).mul (pb_eCross hM hBz hE (pb_bmgam hb)))).add
    ((pb_bGG hM (pb_bgam hb)).add ((pb_cCov hM).mul ((PB.const zero_le_one).mul
      ((pb_bI N).mul (pb_4.mul (PB.const hBz))))))).add
    ((pb_bHess hM hCK hBz hb hbm).add (pb_eMom hM hCK hE))

end Bounds

end YMFlow.M456.Proofs.QuadTransfer
