module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Pin.PrimitiveBounds.Counting

/-! `PinPrimitiveBounds` (L4699–L4707): site and ordered partner counts
convert the coefficient budgets into the two mixed norms. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace PinPrimitiveBounds

private theorem pair_count_bound {Ω G : Type*} [MeasurableSpace Ω] [Fintype G]
    {n : ℕ} (μ : Measure Ω) (p : ℝ)
    (T : Ω → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (F : Finset G) (H : G → Finset G) (m : ℝ) (hm : 0 ≤ m)
    (hMem : ∀ a b, MemLp (fun q => T q a b) (ENNReal.ofReal p) μ)
    (hzero : ∀ x y, x ∉ F ∨ y ∉ H x → ∀ q a b, T q (x, a) (y, b) = 0)
    (hbound : ∀ x y, eLpNorm (fun q => pinBlock (T q) x y)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal m) :
    FormCalc.pairNorm μ p (fun a b q => T q a b) ≤
      Real.sqrt ((F.card : ℝ) * (Finset.univ.sup fun x => (H x).card)) *
        (Fintype.card (Bg.RotPlane n) : ℝ) / Real.sqrt 2 * m := by
  classical
  let P := Bg.RotPlane n
  let e : ((Σ _ : G, G) × (P × P)) ≃ (G × P) × (G × P) :=
    ((Equiv.sigmaEquivProd G G).prodCongr (Equiv.refl (P × P))).trans
      (Equiv.prodProdProdComm G G P P)
  let S := ((F.sigma H).product (Finset.univ : Finset (P × P))).map e.toEmbedding
  have hcard : S.card ≤ F.card * (Finset.univ.sup fun x => (H x).card) *
      (Fintype.card P * Fintype.card P) := by
    dsimp [S]
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Finset.card_sigma]
    apply Nat.mul_le_mul_right
    calc
      (∑ x ∈ F, (H x).card) ≤ ∑ _x ∈ F, Finset.univ.sup (fun x => (H x).card) :=
        Finset.sum_le_sum fun x _ =>
          Finset.le_sup (f := fun x => (H x).card) (Finset.mem_univ x)
      _ = _ := by simp
  have hZ (a : LiftLabel G n × LiftLabel G n) (ha : a ∉ S) :
      lpNorm (fun q => T q a.1 a.2) (ENNReal.ofReal p) μ = 0 := by
    rcases a with ⟨⟨x, α⟩, ⟨y, β⟩⟩
    have hn : x ∉ F ∨ y ∉ H x := by
      by_contra! hh
      apply ha
      apply Finset.mem_map.mpr
      refine ⟨⟨⟨x, y⟩, (α, β)⟩, ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr hh, Finset.mem_univ _⟩
    have hz : (fun q => T q (x, α) (y, β)) = 0 := by
      funext q
      exact hzero x y hn q α β
    simp [hz]
  have hB (a : LiftLabel G n × LiftLabel G n) :
      lpNorm (fun q => T q a.1 a.2) (ENNReal.ofReal p) μ ≤ m := by
    have he := eLpNorm_mono (p := ENNReal.ofReal p) (hMem a.1 a.2).aestronglyMeasurable
      (g := fun q => pinBlock (T q) a.1.1 a.2.1)
      (fun q => PiLp.norm_apply_le (pinBlock (T q) a.1.1 a.2.1) (a.1.2, a.2.2))
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans (hbound _ _))
  have hs := Bg.MixedNorm.squareNorm_le_support μ p
    (fun a : LiftLabel G n × LiftLabel G n => fun q => T q a.1 a.2)
    S m hm hZ (fun a _ => hB a)
  have hh : (S.card : ℝ) ≤ (F.card : ℝ) * (Finset.univ.sup fun x => (H x).card) *
      (Fintype.card P : ℝ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using hcard)
  have hsqrt := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  unfold FormCalc.pairNorm
  calc
    _ ≤ (Real.sqrt S.card * m) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ ≤ (Real.sqrt ((F.card : ℝ) * (Finset.univ.sup fun x => (H x).card)) *
        (Fintype.card P : ℝ) * m) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hm) (by positivity)
    _ = _ := by ring

private theorem error_count_bound {Ω G : Type*} [MeasurableSpace Ω] [Fintype G]
    {n : ℕ} (μ : Measure Ω) (p : ℝ) (e : Ω → LiftLabel G n → ℝ)
    (F : Finset G) (m : ℝ) (hm : 0 ≤ m)
    (hzero : ∀ x ∉ F, ∀ q a, e q (x, a) = 0)
    (hbound : ∀ x, eLpNorm (fun q => liftAtSite (e q) x)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal m) :
    Bg.MixedNorm.squareNorm μ p (fun x q => liftAtSite (e q) x) ≤
      Real.sqrt F.card * m := by
  apply Bg.MixedNorm.squareNorm_le_support μ p _ F m hm
  · intro x hx
    have hz : (fun q => liftAtSite (e q) x) = 0 := by
      funext q
      apply WithLp.ofLp_injective 2
      funext a
      exact hzero x hx q a
    simp [hz]
  · intro x _
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x)

end PinPrimitiveBounds

theorem PinPrimitiveBounds.proof : PinPrimitiveBounds.Stmt := by
  classical
  intro n L J _ R X B k A p M Cp Ce E j _ _ _ _ hEC hready i hi
  obtain ⟨hBki, hBk, hT, he, F, H, u, v, hu, hv, hcountT, hcounte,
    hzeroT, hzeroe, hboundT, hbounde⟩ := hready i hi
  have hBi : 0 < B i := by linarith
  have hBkpos : 0 < B k := by linarith
  have hratio : 1 ≤ B i / B k := (le_div_iff₀ hBkpos).mpr (by simpa using hBki)
  have hpow := Real.rpow_le_rpow_of_exponent_le hratio hEC
  have hpowE : 0 ≤ (B i / B k) ^ E := Real.rpow_nonneg (by positivity) _
  have hpowM : 0 ≤ B i ^ (-M) := Real.rpow_nonneg hBi.le _
  refine ⟨hT, he, ?_, ?_⟩
  · have ht := PinPrimitiveBounds.pair_count_bound (R.law X J) p
      (fun q => R.tensor X k A i q) F H (u / B i * (B i / B k) ^ E)
      (by positivity) hT hzeroT hboundT
    calc
      _ ≤ _ := ht
      _ = (Real.sqrt ((F.card : ℝ) * (Finset.univ.sup fun x => (H x).card)) *
          (Fintype.card (Bg.RotPlane n) : ℝ) / Real.sqrt 2 * u) / B i *
          (B i / B k) ^ E := by ring
      _ ≤ (Cp * ((L : ℝ) ^ j / (L : ℝ) ^ i.val) * (1 + Real.log (B i)) ^ 30) /
          B i * (B i / B k) ^ E :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcountT hBi.le) hpowE
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hpow
        have := Real.log_nonneg (show 1 ≤ B i by linarith)
        positivity
  · have hb := PinPrimitiveBounds.error_count_bound (R.law X J) p
      (fun q => R.error X k A i q) F (v * B i ^ (-M)) (by positivity) hzeroe hbounde
    calc
      _ ≤ _ := hb
      _ = (Real.sqrt F.card * v) * B i ^ (-M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcounte hpowM

end SigmaModel
