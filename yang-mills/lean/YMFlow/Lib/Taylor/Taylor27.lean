module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26

/-!
# YMFlow.Lib.Taylor.Taylor27

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Uniq`
- `YMFlow.M2.Proofs.LaplaceAsymp.YsTaylor`
- `YMFlow.M2.Proofs.TorusMoment.Blocks`
- `YMFlow.M2.Proofs.Vertices.NormBasic`
- `YMFlow.M2.Proofs.BypartsP.RSmooth`
- `YMFlow.M2.Proofs.CovOps.HessZ`
- `YMFlow.M2.Proofs.CriticalField.Wsum`
- `YMFlow.M2.Proofs.CriticalField.Rho`
- `YMFlow.M2.Proofs.CriticalField.Exact`
- `YMFlow.M2.Proofs.CriticalField.Cut`
- `YMFlow.M2.Proofs.CriticalField.CutEq`
- `YMFlow.M2.Proofs.CriticalField.CutTaylor`
- `YMFlow.M2.Proofs.CriticalField.Lim`
- `YMFlow.M2.Proofs.CriticalField.Hess`
- `YMFlow.M2.Proofs.CriticalField.Lin`
- `YMFlow.M2.Proofs.CriticalField.Brk`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ}

/-- **Sums over points with decay from `x` and polynomial weights.** -/
theorem sum_pt_bound {a : ℝ} (ha : 0 < a) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pt ℤ,
    Summable (fun y : Pt ℤ => Real.exp (-(a * pdist x y)) * (1 + (pdist y 0 : ℝ)) ^ n) ∧
    ∑' y : Pt ℤ, Real.exp (-(a * pdist x y)) * (1 + (pdist y 0 : ℝ)) ^ n ≤ M * (1 + (pdist x 0 : ℝ)) ^ n := by
  obtain ⟨K, hK0, hK⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := a / 2) (by positivity) n
  have hs := YMFlow.Lib.Series.summable_decay (a / 2) (by positivity)
  set S : ℝ := ∑' z : Pt ℤ, Real.exp (-(a / 2) * (pdist z 0 : ℝ))
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * S, by positivity, fun x => ?_⟩
  have hsh : Summable fun y : Pt ℤ => Real.exp (-(a / 2) * (pdist x y : ℝ)) := by
    rw [← (Equiv.addRight x).summable_iff]
    refine hs.congr fun z => ?_
    simp [YMFlow.Lib.LatticeSym.pdist_comm' x, YMFlow.Lib.Critical.pdist_add_self]
  have hshS : ∑' y : Pt ℤ, Real.exp (-(a / 2) * (pdist x y : ℝ)) = S := by
    rw [← (Equiv.addRight x).tsum_eq]
    refine tsum_congr fun z => ?_
    simp [YMFlow.Lib.LatticeSym.pdist_comm' x, YMFlow.Lib.Critical.pdist_add_self]
  have hdom : ∀ y : Pt ℤ, Real.exp (-(a * pdist x y)) * (1 + (pdist y 0 : ℝ)) ^ n ≤
      (1 + (pdist x 0 : ℝ)) ^ n * (K * Real.exp (-(a / 2) * (pdist x y : ℝ))) := by
    intro y
    have hxy : (0 : ℝ) ≤ pdist x y := Nat.cast_nonneg _
    have hx0 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
    have ht : (pdist y 0 : ℝ) ≤ pdist x y + pdist x 0 := by
      have := YMFlow.Lib.LatticeSym.pdist_triangle y x 0
      rw [YMFlow.Lib.LatticeSym.pdist_comm' y x] at this
      exact_mod_cast this
    have h1 : (1 + (pdist y 0 : ℝ)) ^ n ≤ ((1 + (pdist x 0 : ℝ)) * (1 + (pdist x y : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have h2 := hK (pdist x y) hxy
    calc Real.exp (-(a * pdist x y)) * (1 + (pdist y 0 : ℝ)) ^ n
        ≤ Real.exp (-(a * pdist x y)) * ((1 + (pdist x 0 : ℝ)) ^ n * (1 + (pdist x y : ℝ)) ^ n) := by
          rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-(a * pdist x y)) * ((1 + (pdist x 0 : ℝ)) ^ n * (K * Real.exp (a / 2 * pdist x y))) := by
          gcongr
      _ = (1 + (pdist x 0 : ℝ)) ^ n * (K * Real.exp (-(a / 2) * (pdist x y : ℝ))) := by
          rw [show Real.exp (-(a / 2) * (pdist x y : ℝ)) =
            Real.exp (a / 2 * pdist x y) * Real.exp (-(a * pdist x y)) by rw [← Real.exp_add]; ring_nf]
          ring
  have hsb : Summable fun y : Pt ℤ => (1 + (pdist x 0 : ℝ)) ^ n * (K * Real.exp (-(a / 2) * (pdist x y : ℝ))) :=
    (hsh.mul_left K).mul_left _
  have hsum : Summable fun y : Pt ℤ => Real.exp (-(a * pdist x y)) * (1 + (pdist y 0 : ℝ)) ^ n :=
    Summable.of_nonneg_of_le (fun y => by positivity) hdom hsb
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hsb).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_mul_left, hshS]; ring

/-- Sums over the free coordinates of a function of the initial point. -/
theorem free_sum (b : ℕ) {g : Pt ℤ → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Summable g) :
    Summable (fun p : FreeLinkZ b N => g p.1.1.1) ∧
      ∑' p : FreeLinkZ b N, g p.1.1.1 ≤ Fintype.card (Dir × LieIdx N) * ∑' y, g y := by
  set G : Pt ℤ × (Dir × LieIdx N) → ℝ := fun z => g z.1 with hGd
  have hG0 : 0 ≤ G := fun z => hg0 z.1
  have hinner : ∀ y, Summable fun k : Dir × LieIdx N => G (y, k) := fun y => (hasSum_fintype _).summable
  have htin : ∀ y, ∑' k : Dir × LieIdx N, G (y, k) = Fintype.card (Dir × LieIdx N) * g y := fun y => by
    rw [tsum_fintype]; simp [G, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGs : Summable G := (summable_prod_of_nonneg hG0).2 ⟨hinner, by simp_rw [htin]; exact hg.mul_left _⟩
  set ι : FreeLinkZ b N → Pt ℤ × (Dir × LieIdx N) := fun p => (p.1.1.1, (p.1.1.2, p.1.2)) with hιd
  have hι : Function.Injective ι := by
    intro p p' h
    simp only [ι, Prod.mk.injEq] at h
    apply Subtype.ext
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (Prod.ext h1 h2) h3
  have hs : Summable fun p : FreeLinkZ b N => g p.1.1.1 := hGs.comp_injective hι
  refine ⟨hs, ?_⟩
  have h1 : ∑' p : FreeLinkZ b N, g p.1.1.1 ≤ ∑' z, G z :=
    hs.tsum_le_tsum_of_inj ι hι (fun z _ => hG0 z) (fun p => le_rfl) hGs
  refine h1.trans (le_of_eq ?_)
  rw [hGs.tsum_prod' hinner]
  simp_rw [htin]
  rw [tsum_mul_left]

/-- **Uniqueness**: a solution of `H d = 0` of polynomial growth vanishes. -/
theorem uniq {b : ℕ} (hb : 0 < b) (H Cm : FreeLinkZ b N → FreeLinkZ b N → ℝ)
    (hinv : IsInvExpZ (fun p p' => (H p p' : ℂ)) (fun p p' => (Cm p p' : ℂ)))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hH : ∀ p p', |H p p'| ≤ C₁ * Real.exp (-(c₁ * pdist (M2.cellZ b p.1.1.1) (M2.cellZ b p'.1.1.1))))
    (dc : FreeLinkZ b N → ℝ) {M : ℝ} {n : ℕ} (hdc : ∀ p, |dc p| ≤ M * (1 + (pdist p.1.1.1 0 : ℝ)) ^ n)
    (hHd : ∀ p, ∑' p', H p p' * dc p' = 0) (p₀ : FreeLinkZ b N) : dc p₀ = 0 := by
  obtain ⟨⟨c₀, C₀, hc₀, hC⟩, -, hs2, -, hCH⟩ := hinv
  have hCr : ∀ p p', |Cm p p'| ≤ C₀ * Real.exp (-(c₀ * pdist p.1.1.1 p'.1.1.1)) := fun p p' => by
    have := hC p p'
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hCHr : ∀ p p'', ∑' p', Cm p p' * H p' p'' = if p = p'' then 1 else 0 := by
    intro p p''
    have h := hCH p p''
    simp_rw [← Complex.ofReal_mul] at h
    rw [← Complex.ofReal_tsum] at h
    have h' : ((∑' p', Cm p p' * H p' p'' : ℝ) : ℂ) = ((if p = p'' then 1 else 0 : ℝ) : ℂ) := by
      rw [h]; split_ifs <;> simp
    exact_mod_cast h'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set a : ℝ := c₁ / b with ha
  have ha0 : 0 < a := div_pos hc₁ hb'
  have hC₁ : 0 ≤ C₁ := by
    have h1 := (abs_nonneg _).trans (hH p₀ p₀)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hHa : ∀ p p', |H p p'| ≤ C₁ * Real.exp c₁ * Real.exp (-(a * pdist p.1.1.1 p'.1.1.1)) := by
    intro p p'
    refine (hH p p').trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁
    have h := pdist_le_cell b hb p.1.1.1 p'.1.1.1
    rw [ha]
    have : (pdist p.1.1.1 p'.1.1.1 : ℝ) / b ≤ pdist (M2.cellZ b p.1.1.1) (M2.cellZ b p'.1.1.1) + 1 := by
      rw [div_le_iff₀ hb']; linarith
    have e1 : c₁ / b * (pdist p.1.1.1 p'.1.1.1 : ℝ) = c₁ * ((pdist p.1.1.1 p'.1.1.1 : ℝ) / b) := by ring
    rw [e1]
    nlinarith
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hdc p₀)) (by positivity)
  obtain ⟨M₁, hM₁0, hM₁⟩ := sum_pt_bound ha0 n
  obtain ⟨M₂, hM₂0, hM₂⟩ := sum_pt_bound hc₀ n
  have hC₀ : 0 ≤ C₀ := by
    have h1 := (norm_nonneg _).trans (hC p₀ p₀)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  set κ : ℝ := (Fintype.card (Dir × LieIdx N) : ℝ) with hκ
  set Cb : ℝ := C₀ * (C₁ * Real.exp c₁) * M with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set G : FreeLinkZ b N → FreeLinkZ b N → ℝ := fun p' p => Cb * (Real.exp (-(c₀ * pdist p₀.1.1.1 p'.1.1.1)) *
    (Real.exp (-(a * pdist p'.1.1.1 p.1.1.1)) * (1 + (pdist p.1.1.1 0 : ℝ)) ^ n)) with hG
  have hG0 : ∀ p' p, 0 ≤ G p' p := fun p' p => by positivity
  have hF : ∀ p' p, |Cm p₀ p' * H p' p * dc p| ≤ G p' p := by
    intro p' p
    rw [abs_mul, abs_mul]
    calc |Cm p₀ p'| * |H p' p| * |dc p| ≤ (C₀ * Real.exp (-(c₀ * pdist p₀.1.1.1 p'.1.1.1))) *
          (C₁ * Real.exp c₁ * Real.exp (-(a * pdist p'.1.1.1 p.1.1.1))) * (M * (1 + (pdist p.1.1.1 0 : ℝ)) ^ n) :=
          mul_le_mul (mul_le_mul (hCr _ _) (hHa _ _) (abs_nonneg _) (by positivity)) (hdc p) (abs_nonneg _)
            (by positivity)
      _ = G p' p := by simp only [hG, hCb]; ring
  have hinner : ∀ p', Summable (fun p => G p' p) ∧ ∑' p, G p' p ≤
      Cb * Real.exp (-(c₀ * pdist p₀.1.1.1 p'.1.1.1)) * (κ * M₁) * (1 + (pdist p'.1.1.1 0 : ℝ)) ^ n := by
    intro p'
    obtain ⟨h1, h2⟩ := free_sum (N := N) b (g := fun y => Real.exp (-(a * pdist p'.1.1.1 y)) *
      (1 + (pdist y 0 : ℝ)) ^ n) (fun y => by positivity) (hM₁ p'.1.1.1).1
    refine ⟨(h1.mul_left _).mul_left _, ?_⟩
    simp only [hG]
    rw [tsum_mul_left, tsum_mul_left]
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hM₁ p'.1.1.1).2 (by positivity))
    calc Cb * (Real.exp (-(c₀ * pdist p₀.1.1.1 p'.1.1.1)) * ∑' p : FreeLinkZ b N,
          Real.exp (-(a * pdist p'.1.1.1 p.1.1.1)) * (1 + (pdist p.1.1.1 0 : ℝ)) ^ n)
        ≤ Cb * (Real.exp (-(c₀ * pdist p₀.1.1.1 p'.1.1.1)) * (κ * (M₁ * (1 + (pdist p'.1.1.1 0 : ℝ)) ^ n))) := by
          gcongr
      _ = _ := by ring
  have hout : Summable fun p' => ∑' p, G p' p := by
    obtain ⟨h1, -⟩ := free_sum (N := N) b (g := fun y => Real.exp (-(c₀ * pdist p₀.1.1.1 y)) *
      (1 + (pdist y 0 : ℝ)) ^ n) (fun y => by positivity) (hM₂ p₀.1.1.1).1
    refine Summable.of_nonneg_of_le (fun p' => tsum_nonneg fun p => hG0 p' p) (fun p' => (hinner p').2) ?_
    have := (h1.mul_left (Cb * (κ * M₁)))
    refine this.congr fun p' => by ring
  have hGs : Summable (Function.uncurry G) :=
    (summable_prod_of_nonneg fun z => hG0 z.1 z.2).2 ⟨fun p' => (hinner p').1, hout⟩
  have hFs : Summable (Function.uncurry fun p' p => Cm p₀ p' * H p' p * dc p) :=
    Summable.of_norm_bounded hGs fun z => by rw [Real.norm_eq_abs]; exact hF z.1 z.2
  have hδ : dc p₀ = ∑' p, (∑' p', Cm p₀ p' * H p' p) * dc p := by
    simp_rw [hCHr p₀]
    have e1 : (fun p => (if p₀ = p then (1 : ℝ) else 0) * dc p) = fun p => if p = p₀ then dc p₀ else 0 := by
      funext p
      by_cases h : p = p₀
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [e1, tsum_ite_eq]
  rw [hδ]
  calc ∑' p, (∑' p', Cm p₀ p' * H p' p) * dc p = ∑' p, ∑' p', Cm p₀ p' * H p' p * dc p :=
        tsum_congr fun p => (tsum_mul_right).symm
    _ = ∑' p', ∑' p, Cm p₀ p' * H p' p * dc p := hFs.tsum_comm
    _ = ∑' p', Cm p₀ p' * ∑' p, H p' p * dc p := tsum_congr fun p' => by
        rw [← tsum_mul_left]; exact tsum_congr fun p => by ring
    _ = 0 := by simp [hHd]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Finset
open scoped Nat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem taylorCoeff_zero_eq (f : ℝ → ℝ) : taylorCoeff 0 f = f 0 := by
  simp [taylorCoeff]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {L : ℕ+}

/-- Conjugation of all components by `V`. -/
def adF (V : SU N) : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e =>
    (YMFlow.Lib.SUChart.adL V).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e)

theorem adF_apply (V : SU N) (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    adF V A e = adSU V (A e) := rfl

theorem adF_atLink (V : SU N) (e : Link (Torus L)) (X : Lie N) :
    adF V (atLink e X) = atLink e (adSU V X) := by
  funext e'
  rw [adF_apply]
  by_cases h : e' = e
  · subst h; simp [atLink]
  · simp [atLink, h, YMFlow.Lib.SUChart.adSU_zero]

theorem expField_adF (V : SU N) (A : Field (Torus L) (Lie N)) :
    expField (adF V A) = gaugeAct (fun _ => V) (expField A) := by
  funext e
  simp only [expField, adF_apply, gaugeAct, YMFlow.Lib.SUChart.expSU_adSU]

/-- The bilinear form `(X, Y) ↦ T[u X, v Y]`. -/
def bilinT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (u v : Lie N →ₗ[ℝ] E) :
    Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => T ![u X, v Y])
    (fun X X' Y => by
      have := T.map_update_add ![0, v Y] 0 (u X) (u X')
      rw [YMFlow.Lib.Misc.upd0, YMFlow.Lib.Misc.upd0, YMFlow.Lib.Misc.upd0] at this
      rw [map_add]; exact this)
    (fun r X Y => by
      have := T.map_update_smul ![0, v Y] 0 r (u X)
      rw [YMFlow.Lib.Misc.upd0, YMFlow.Lib.Misc.upd0] at this
      rw [map_smul]; exact this)
    (fun X Y Y' => by
      have := T.map_update_add ![u X, 0] 1 (v Y) (v Y')
      rw [YMFlow.Lib.Misc.upd1, YMFlow.Lib.Misc.upd1, YMFlow.Lib.Misc.upd1] at this
      rw [map_add]; exact this)
    (fun r X Y => by
      have := T.map_update_smul ![u X, 0] 1 r (v Y)
      rw [YMFlow.Lib.Misc.upd1, YMFlow.Lib.Misc.upd1] at this
      rw [map_smul]; exact this)

theorem bilinT_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (u v : Lie N →ₗ[ℝ] E) (X Y : Lie N) :
    bilinT T u v X Y = T ![u X, v Y] := rfl

/-- `X ↦ X δ_e`. -/
def atLinkL (e : Link (Torus L)) : Lie N →ₗ[ℝ] Field (Torus L) (Lie N) :=
  LinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e

theorem atLinkL_apply (e : Link (Torus L)) (X : Lie N) : atLinkL e X = atLink e X := rfl

/-- Conjugation invariance of `G` gives conjugation invariance of `D²G(0)`. -/
theorem hess_adF {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0)
    (hconj : ∀ (V : SU N) A, G (adF V A) = G A) (V : SU N) (B C : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 G 0 ![adF V B, adF V C] = iteratedFDeriv ℝ 2 G 0 ![B, C] := by
  have e1 : G ∘ adF V = G := funext fun A => hconj V A
  have hG' : ContDiffAt ℝ (2 : ℕ) G (adF V (0 : Field (Torus L) (Lie N))) := by
    rw [map_zero]; exact hG
  have h := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (adF V) hG' (i := 2) le_rfl
  rw [e1, map_zero] at h
  conv_rhs => rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

theorem inner_basis_self (a : LieIdx N) : inner ℝ (lieBasis N a) (lieBasis N a) = (1 : ℝ) := by
  simp

/-- **The blocks are scalar**: `bilinOf Q (Xδ_e) (Yδ_f) = blockScalar Q e f ⟨X,Y⟩` for
`Q(B) = D²G(0)[B,B]` with `G` conjugation invariant. -/
theorem block_scalar {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0)
    (hconj : ∀ (V : SU N) A, G (adF V A) = G A) (e f : Link (Torus L)) (X Y : Lie N) :
    bilinOf (fun B => iteratedFDeriv ℝ 2 G 0 ![B, B]) (atLink e X) (atLink f Y) =
      blockScalar (fun B => iteratedFDeriv ℝ 2 G 0 ![B, B]) e f * inner ℝ X Y := by
  set T := iteratedFDeriv ℝ 2 G 0
  have hb : ∀ X Y, bilinOf (fun B => T ![B, B]) (atLink e X) (atLink f Y) = T ![atLink e X, atLink f Y] :=
    fun X Y => bilinOf_hess hG _ _
  obtain ⟨l, hl⟩ := (YMFlow.Lib.Misc.commutant N).2.1 (bilinT T (atLinkL e) (atLinkL f)) (fun V X Y => by
    simp only [bilinT_apply, atLinkL_apply, ← adF_atLink]
    exact hess_adF hG hconj V _ _)
  have hl' : ∀ X Y, T ![atLink e X, atLink f Y] = l * inner ℝ X Y := fun X Y => hl X Y
  rw [hb, hl']
  by_cases h0 : Fintype.card (LieIdx N) = 0
  · have : IsEmpty (LieIdx N) := Fintype.card_eq_zero_iff.1 h0
    have hs : Subsingleton (Lie N) := by
      have h1 : Module.finrank ℝ (Lie N) = 0 := by
        rw [← Fintype.card_fin (Module.finrank ℝ (Lie N))]; exact h0
      exact Module.finrank_zero_iff.1 h1
    rw [Subsingleton.elim X 0]
    simp
  · congr 1
    unfold blockScalar
    simp only [hb, hl', inner_basis_self, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (LieIdx N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    field_simp

/-- `blockScalar` of `Q(B) = D²G(0)[B,B]` is the average of the diagonal entries. -/
theorem blockScalar_hess {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0)
    (e f : Link (Torus L)) :
    blockScalar (fun B => iteratedFDeriv ℝ 2 G 0 ![B, B]) e f =
      (Fintype.card (LieIdx N) : ℝ)⁻¹ *
        ∑ a, iteratedFDeriv ℝ 2 G 0 ![atLink e (lieBasis N a), atLink f (lieBasis N a)] := by
  unfold blockScalar
  simp only [bilinOf_hess hG]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem psiS_adF (d : AdmissibleData N c C Cj L α H) (V : SU N) (A : Field (Torus L) (Lie N)) :
    psiS d (adF V A) = psiS d A := by
  unfold psiS
  rw [expField_adF, d.W_inv.1]
  have h := d.E_inv.1 (fun _ => V) (expField A)
  simp only at h
  rw [h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ}
variable {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}

theorem kernANorm_add_le (F G : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r (fun s => F s + G s) ≤ YMFlow.M2.kernANorm pos r F + YMFlow.M2.kernANorm pos r G := by
  unfold YMFlow.M2.kernANorm
  refine iSup₂_le fun x i => ?_
  calc _ ≤ ∑' es : {es : Fin d → X // es i = x},
        (ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
          ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞) +
        ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
          ∑ α : Fin d → LieIdx N, (‖G (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        gcongr with α
        exact_mod_cast nnnorm_add_le _ _
    _ = _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun (x : X) (i : Fin d) => ∑' es : {es : Fin d → X // es i = x},
          ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
            ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) x i)
        (le_iSup₂ (f := fun (x : X) (i : Fin d) => ∑' es : {es : Fin d → X // es i = x},
          ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
            ∑ α : Fin d → LieIdx N, (‖G (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) x i)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {L : ℕ+}

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A Lie field restricted to `S + p`, in the coordinates of `S`. -/
def rB (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Field ℤ (Lie N)) : S → Lie N := fun l => B (l.1.1 + p, l.1.2)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem rB_smul (S : Finset (Link ℤ)) (p : Pt ℤ) (r : ℝ) (B : Field ℤ (Lie N)) : rB S p (r • B) = r • rB S p B :=
  rfl

theorem rB_zero (S : Finset (Link ℤ)) (p : Pt ℤ) : rB S p (0 : Field ℤ (Lie N)) = 0 := rfl

theorem norm_rB_le (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Field ℤ (Lie N)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l ∈ S, ‖B (l.1 + p, l.2)‖ ≤ C) : ‖rB S p B‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun l => h l.1 l.2

/-- `Y` at the link `e`, in the coordinates of the links of `S` translated by `p`. -/
def rv (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (Y : Lie N) : S → Lie N := rB S p (atLink e Y)

theorem norm_rv_le (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (Y : Lie N) : ‖rv S p e Y‖ ≤ ‖Y‖ := by
  refine norm_rB_le S p _ (norm_nonneg Y) fun l _ => ?_
  simp only [atLink, Pi.single_apply]
  split_ifs <;> simp

theorem rv_eq_zero (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (Y : Lie N)
    (he : ((e.1 - p, e.2) : Link ℤ) ∉ S) : rv S p e Y = 0 := by
  funext l
  simp only [rv, rB, atLink, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro h
  apply he
  have : ((e.1 - p, e.2) : Link ℤ) = l.1 := by
    rw [← h]; simp
  rw [this]; exact l.2

theorem translate_expMul (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (b a : Field ℤ (Lie N)) (U₁ : Field ℤ (SU N)) :
    f (translate p (expMul b (expMul a U₁))) = Gc f S (translate p U₁) (rB S p b, rB S p a) := by
  unfold Gc
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, expMul, extendZero, dif_pos hl', rB]

theorem chart_translate (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (a : Field ℤ (Lie N)) (U₁ : Field ℤ (SU N)) :
    chart f S (translate p (expMul a U₁)) = fun w => Gc f S (translate p U₁) (w, rB S p a) := by
  funext w
  unfold chart Gc
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, expMul, extendZero, dif_pos hl', rB]

theorem term_line (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (s : ℝ) :
    f (translate p (expMul (s • atLink e Y) U)) = chart f S (translate p U) (s • rv S p e Y) := by
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, expMul, extendZero, dif_pos hl', Pi.smul_apply, rv, rB]

/-- The derivative of `U ↦ f(θ_p U)` at `e` in the direction `Y`. -/
def gterm (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (p : Pt ℤ) (U : Field ℤ (SU N)) (e : Link ℤ)
    (Y : Lie N) : ℝ :=
  fderiv ℝ (chart f S (translate p U)) 0 (rv S p e Y)

theorem gterm_hasDerivAt (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (p : Pt ℤ) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) :
    HasDerivAt (fun s : ℝ => f (translate p (expMul (s • atLink e Y) U))) (gterm f S p U e Y) 0 := by
  simp only [term_line f S hd]
  have hl : HasDerivAt (fun s : ℝ => s • rv S p e Y) (rv S p e Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (rv S p e Y)
  have hdiff : HasFDerivAt (chart f S (translate p U)) (fderiv ℝ (chart f S (translate p U)) 0)
      ((0 : ℝ) • rv S p e Y) := by
    rw [zero_smul]; exact ((hf (translate p U)).differentiableAt (by simp)).hasFDerivAt
  exact hdiff.comp_hasDerivAt (0 : ℝ) hl

theorem abs_gterm_le (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (p : Pt ℤ) (U : Field ℤ (SU N))
    (e : Link ℤ) (Y : Lie N) : |gterm f S p U e Y| ≤ ‖derivX f S (translate p U) 1‖ * ‖Y‖ := by
  unfold gterm derivX
  rw [norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (chart f S (translate p U)) 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_rv_le S p e Y) (norm_nonneg _))

theorem gterm_eq_zero (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (p : Pt ℤ) (U : Field ℤ (SU N))
    (e : Link ℤ) (Y : Lie N) (he : ((e.1 - p, e.2) : Link ℤ) ∉ S) : gterm f S p U e Y = 0 := by
  unfold gterm
  rw [rv_eq_zero S p e Y he, map_zero]

theorem gterm_eq_phiT (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (a : Field ℤ (Lie N)) (U₁ : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (hD : DifferentiableAt ℝ (Gc f S (translate p U₁)) (0, rB S p a)) :
    gterm f S p (expMul a U₁) e Y = phiT f S (translate p U₁) ![(rv S p e Y, 0)] (rB S p a) := by
  unfold gterm phiT
  rw [chart_translate f S hd, iteratedFDeriv_one_apply]
  have h : HasFDerivAt (fun w => Gc f S (translate p U₁) (w, rB S p a))
      ((fderiv ℝ (Gc f S (translate p U₁)) (0, rB S p a)).comp (ContinuousLinearMap.inl ℝ _ _)) 0 :=
    HasFDerivAt.comp (g := Gc f S (translate p U₁)) (f := fun w : S → Lie N => (w, rB S p a)) (0 : S → Lie N)
      hD.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : S → Lie N) (rB S p a))
  rw [h.fderiv]
  rfl

theorem hterm_fun (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N) :
    (fun τ : Fin 2 → ℝ => f (translate p (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U))) =
      chart f S (translate p U) ∘ lin2 (rv S p e Y) (rv S p e' Y') := by
  funext τ
  show _ = f (expMul (extendZero S (lin2 (rv S p e Y) (rv S p e' Y') τ)) (translate p U))
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, expMul, extendZero, dif_pos hl', lin2_apply, Fin.sum_univ_two,
    Pi.add_apply, Pi.smul_apply, rv, rB, atLink, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, zero_add]

theorem hterm_chart (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N)
    (hc : ContDiffAt ℝ 2 (chart f S (translate p U)) 0) :
    hterm f p U e e' Y Y' = iteratedFDeriv ℝ 2 (chart f S (translate p U)) 0 ![rv S p e Y, rv S p e' Y'] := by
  unfold hterm dirDeriv
  simp only
  rw [hterm_fun f S hd]
  have hc' : ContDiffAt ℝ 2 (chart f S (translate p U)) (lin2 (rv S p e Y) (rv S p e' Y') 0) := by
    rw [map_zero]; exact hc
  rw [iteratedFDeriv_comp_right_at _ hc' le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp [lin2_apply]

theorem hterm_eq_phiT (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (a : Field ℤ (Lie N)) (U₁ : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N)
    (hD : ContDiffAt ℝ 2 (Gc f S (translate p U₁)) (0, rB S p a)) :
    hterm f p (expMul a U₁) e e' Y Y' =
      phiT f S (translate p U₁) ![(rv S p e Y, 0), (rv S p e' Y', 0)] (rB S p a) := by
  set G := Gc f S (translate p U₁)
  set v := rB S p a
  have hch : chart f S (translate p (expMul a U₁)) =
      (fun z => G ((0, v) + z)) ∘ ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N) := by
    rw [chart_translate f S hd]
    funext w
    simp [G, v]
  have hG : ContDiffAt ℝ 2 (fun z => G ((0, v) + z)) (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N) 0) := by
    have h0 : ((0 : S → Lie N), v) + ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N) 0 = (0, v) := by simp
    have hD' : ContDiffAt ℝ 2 G (((0 : S → Lie N), v) + ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N) 0) := by
      rw [h0]; exact hD
    exact hD'.comp (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N) 0)
      ((contDiffAt_const (c := ((0 : S → Lie N), v))).add contDiffAt_id)
  have hc : ContDiffAt ℝ 2 (chart f S (translate p (expMul a U₁))) 0 := by
    rw [hch]
    exact hG.comp (0 : S → Lie N) (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N)).contDiff.contDiffAt
  rw [hterm_chart f S hd p _ e e' Y Y' hc, hch, iteratedFDeriv_comp_right_at _ hG le_rfl,
    iteratedFDeriv_comp_add_left]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  unfold phiT
  congr 1
  funext i
  fin_cases i <;> simp

/-- The weight `‖a_S‖_{C^1}` of the terms with `e - p ∈ S`, times `‖Y‖`. -/
theorem abs_gterm_W (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) : |gterm (W.a q.2) q.2 q.1 U e Y| ≤ wq W 1 0 e q * ‖Y‖ := by
  unfold wq
  split_ifs with h
  · rw [pow_zero, one_mul]
    exact (abs_gterm_le _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (norm_derivX_le W q.2 _ le_rfl) (norm_nonneg _))
  · rw [gterm_eq_zero _ _ _ _ _ _ h, abs_zero, zero_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem gterm_hasDerivAt_of (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (hdiff : DifferentiableAt ℝ (chart f S (translate p U)) 0) :
    HasDerivAt (fun s : ℝ => f (translate p (expMul (s • atLink e Y) U)) - f (translate p U))
      (gterm f S p U e Y) 0 := by
  simp only [term_line f S hd]
  have hl : HasDerivAt (fun s : ℝ => s • rv S p e Y) (rv S p e Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (rv S p e Y)
  have hd' : HasFDerivAt (chart f S (translate p U)) (fderiv ℝ (chart f S (translate p U)) 0)
      ((0 : ℝ) • rv S p e Y) := by
    rw [zero_smul]; exact hdiff.hasFDerivAt
  exact (hd'.comp_hasDerivAt (0 : ℝ) hl).sub_const _

/-- The coarse term at `V_f = exp(tA)`, `U = exp(a)` is a value of `Ψρ`. -/
theorem gterm_rho_eq (K : Construction N ε) (i : Dir) (A : Lie N) (t : ℝ) (p : Pt ℤ) (a : Field ℤ (Lie N))
    (e : Link ℤ) (Y : Lie N) (hD : DifferentiableAt ℝ (Rρ K i A) (t, (0, rB (YMFlow.Lib.Taylor.XB K) p a))) :
    gterm (gρ K (expSU (t • A)) i) (YMFlow.Lib.Taylor.XB K) p (expMul a 1) e Y = Ψρ K i A (rv (YMFlow.Lib.Taylor.XB K) p e Y) (t, rB (YMFlow.Lib.Taylor.XB K) p a) := by
  have hG : DifferentiableAt ℝ (Gc (gρ K (expSU (t • A)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1)) (0, rB (YMFlow.Lib.Taylor.XB K) p a) := by
    have h := hD.comp (0, rB (YMFlow.Lib.Taylor.XB K) p a) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t
      ((0 : YMFlow.Lib.Taylor.XB K → Lie N), rB (YMFlow.Lib.Taylor.XB K) p a)).differentiableAt
    exact h
  rw [gterm_eq_phiT _ _ (dep_gρ K _ i) p a 1 e Y hG]
  unfold phiT Ψρ
  rw [iteratedFDeriv_one_apply]
  have h := HasFDerivAt.comp (g := Rρ K i A)
    (f := fun y : (YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N) => (t, y)) ((0 : YMFlow.Lib.Taylor.XB K → Lie N), rB (YMFlow.Lib.Taylor.XB K) p a)
    hD.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ((0 : YMFlow.Lib.Taylor.XB K → Lie N), rB (YMFlow.Lib.Taylor.XB K) p a))
  have e1 : Gc (gρ K (expSU (t • A)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1) = Rρ K i A ∘ fun y => (t, y) := rfl
  rw [e1, h.fderiv]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- On the links of a term containing `e`, `|Ã| ≤ (3|e| + 3)(1 + d(S))`. -/
theorem norm_rB_aT_le (b : ℕ) (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) (S : Finset (Link ℤ)) (p : Pt ℤ)
    (e : Link ℤ) (he : ((e.1 - p, e.2) : Link ℤ) ∈ S) :
    ‖rB S p (aT b X)‖ ≤ (3 * (pdist e.1 0 : ℝ) + 3) * (1 + (dOrigin S : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  refine norm_rB_le S p _ (by positivity) fun l hl => ?_
  have h1 := norm_aT_le b hb X hX ((l.1 + p, l.2) : Link ℤ)
  have h2 : pdist (l.1 + p) e.1 ≤ dOrigin S := by
    rw [YMFlow.Lib.LatticeSym.pdist_comm']
    exact YMFlow.Lib.Taylor.pdist_le_of_mem_CriticalField (p := p) (f := ((l.1 + p, l.2) : Link ℤ)) he (by simpa using hl)
  have h3 := YMFlow.Lib.LatticeSym.pdist_triangle (l.1 + p) e.1 0
  have h3' : (pdist (l.1 + p) 0 : ℝ) ≤ pdist e.1 0 + dOrigin S := by
    have : (pdist (l.1 + p) 0 : ℝ) ≤ (pdist (l.1 + p) e.1 : ℝ) + pdist e.1 0 := by exact_mod_cast h3
    have h2' : (pdist (l.1 + p) e.1 : ℝ) ≤ dOrigin S := by exact_mod_cast h2
    linarith
  calc ‖aT b X (l.1 + p, l.2)‖ ≤ 3 * (pdist (l.1 + p) 0 : ℝ) + 1 := h1
    _ ≤ 3 * (pdist e.1 0 + dOrigin S) + 1 := by linarith
    _ ≤ _ := by nlinarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem piL_apply (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Linf N) : piL S p B = rB S p (fun f => B f) := rfl

theorem norm_piL_le (S : Finset (Link ℤ)) (p : Pt ℤ) : ‖piL (N := N) S p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => ?_
  rw [one_mul, piL_apply]
  exact norm_rB_le S p _ (norm_nonneg B) fun l _ => lp.norm_apply_le_norm ENNReal.top_ne_zero B _

theorem norm_piL_apply_le (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Linf N) : ‖piL S p B‖ ≤ ‖B‖ := by
  calc ‖piL S p B‖ ≤ ‖piL (N := N) S p‖ * ‖B‖ := (piL S p).le_opNorm B
    _ ≤ 1 * ‖B‖ := by gcongr; exact norm_piL_le S p
    _ = ‖B‖ := one_mul _

/-- The weight of a W-term with the direction `rv`. -/
theorem rv_weight_le (W : LocalTerms N c Cj) (q : Pt ℤ × Finset (Link ℤ)) (e : Link ℤ) (Y : Lie N) (k m : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) * ‖rv q.2 q.1 e Y‖ ≤
      C * ‖Y‖ * wq W k m e q := by
  by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
  · have hwq : wq W k m e q = (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal := if_pos he
    rw [hwq]
    have h1 := norm_rv_le q.2 q.1 e Y
    have h2 : 0 ≤ (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal := by positivity
    calc C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) * ‖rv q.2 q.1 e Y‖
        ≤ C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) * ‖Y‖ := by gcongr
      _ = _ := by ring
  · rw [rv_eq_zero q.2 q.1 e Y he, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hC (norm_nonneg Y)) (wq_nonneg _ _ _ _ _)

theorem prod_norm_rv (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (Y : Lie N) :
    ∏ j : Fin 1, ‖(![(rv S p e Y, 0)] : Fin 1 → (S → Lie N) × (S → Lie N)) j‖ = ‖rv S p e Y‖ := by
  simp [Prod.norm_def]

/-- The derivative bounds of the W-terms at `0`. -/
theorem phi_bound (n : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (W : LocalTerms N c Cj) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)), ∀ j ≤ n,
      ContDiffAt ℝ j (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0 ∧
      ‖iteratedFDeriv ℝ j (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0‖ ≤
        Cw * ‖Y‖ * wq W (1 + n) (4 * (1 + n)) e q := by
  obtain ⟨δ, Cw, hδ, hCw, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 1 n
  refine ⟨Cw, hCw, fun W e Y q j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hW W q.2 1 ![(rv q.2 q.1 e Y, 0)] 0 (by rw [norm_zero]; exact hδ) j hj
  refine ⟨h1, h2.trans ?_⟩
  rw [prod_norm_rv]
  exact rv_weight_le W q e Y _ _ hCw

/-- The function of the two parameters for one term. -/
theorem term_two (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N) (τ : Fin 2 → ℝ) :
    f (translate p (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)) =
      chart f S (translate p U) (lin2 (rv S p e Y) (rv S p e' Y') τ) :=
  congrFun (hterm_fun f S hd p U e e' Y Y') τ

theorem hterm_eq_g2 (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N) :
    hterm f p U e e' Y Y' =
      iteratedFDeriv ℝ 2 (g2 f S (translate p U) (rv S p e Y) (rv S p e' Y')) 0 (fun i => Pi.single i 1) := by
  unfold hterm
  rw [dirDeriv_two, hterm_fun f S hd]
  have e1 : g2 f S (translate p U) (rv S p e Y) (rv S p e' Y') = fun y =>
      chart f S (translate p U) (lin2 (rv S p e Y) (rv S p e' Y') y) - chart f S (translate p U) 0 := rfl
  rw [e1, iteratedFDeriv_sub_const_succ]
  rfl

/-- **The W-part of the second derivative**, term by term. -/
theorem hess_W (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N) :
    ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ =>
      W.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)) 0 ∧
    dirDeriv (fun A => W.diff U (expMul A U)) 0 ![e, e'] ![Y, Y'] =
      ∑' q : Pt ℤ × Finset (Link ℤ), hterm (W.a q.2) q.1 U e e' Y Y' := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 0 2
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖Y‖ + ‖Y'‖ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith [norm_nonneg Y, norm_nonneg Y']
  have hL0 : 0 < L := by linarith
  have hF : (fun τ : Fin 2 → ℝ =>
      W.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)) =
      fun τ => ∑' q : Pt ℤ × Finset (Link ℤ),
        g2 (W.a q.2) q.2 (translate q.1 U) (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y') τ := by
    funext τ
    unfold LocalTerms.diff
    refine tsum_congr fun q => ?_
    rw [g2, term_two (W.a q.2) q.2 (W.dep q.2), term_two_zero]
  -- the bounds
  have hlin : ∀ q : Pt ℤ × Finset (Link ℤ), ‖lin2 (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')‖ ≤ L := fun q => by
    have h1 := norm_lin2_le (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')
    have h2 := norm_rv_le q.2 q.1 e Y
    have h3 := norm_rv_le q.2 q.1 e' Y'
    rw [hL]; linarith
  have hτ : ∀ q : Pt ℤ × Finset (Link ℤ), ∀ τ ∈ Metric.ball (0 : Fin 2 → ℝ) (δ / L),
      ‖lin2 (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y') τ‖ < δ := by
    intro q τ hτs
    rw [mem_ball_zero_iff] at hτs
    calc ‖lin2 (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y') τ‖ ≤ L * ‖τ‖ :=
          ((lin2 (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')).le_opNorm τ).trans
            (mul_le_mul_of_nonneg_right (hlin q) (norm_nonneg τ))
      _ < L * (δ / L) := mul_lt_mul_of_pos_left hτs hL0
      _ = δ := by field_simp
  have hchart : ∀ (q : Pt ℤ × Finset (Link ℤ)) (v : q.2 → Lie N), ‖v‖ < δ → ∀ j : ℕ, j ≤ 2 →
      ContDiffAt ℝ j (chart (W.a q.2) q.2 (translate q.1 U)) v ∧
      ‖iteratedFDeriv ℝ j (chart (W.a q.2) q.2 (translate q.1 U)) v‖ ≤
        C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal) := by
    intro q v hv j hj
    obtain ⟨h1, h2⟩ := hb W q.2 (translate q.1 U) ![] v hv j hj
    rw [phiT_nil] at h1 h2
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h2
    exact ⟨h1, h2⟩
  have hball : (0 : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) (δ / L) := Metric.mem_ball_self (div_pos hδ hL0)
  have hgc : ∀ q : Pt ℤ × Finset (Link ℤ), ContDiffOn ℝ 2
      (g2 (W.a q.2) q.2 (translate q.1 U) (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')) (Metric.ball 0 (δ / L)) :=
    fun q τ hτs => (g2_contDiffAt _ _ τ (hchart q _ (hτ q τ hτs) 2 le_rfl).1).contDiffWithinAt
  have hgb : ∀ i ≤ 2, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ τ ∈ Metric.ball (0 : Fin 2 → ℝ) (δ / L),
      ‖iteratedFDeriv ℝ i (g2 (W.a q.2) q.2 (translate q.1 U) (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')) τ‖ ≤
        2 * (C * (wq W (0 + 2) (4 * (0 + 2)) e q + wq W (0 + 2) (4 * (0 + 2)) e' q)) * L ^ 2 := by
    intro i hi q τ hτs
    have hwe := wq_nonneg W (0 + 2) (4 * (0 + 2)) e q
    have hwe' := wq_nonneg W (0 + 2) (4 * (0 + 2)) e' q
    by_cases hin : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∨ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
    · have hw : C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal) ≤
          C * (wq W (0 + 2) (4 * (0 + 2)) e q + wq W (0 + 2) (4 * (0 + 2)) e' q) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rcases hin with h | h
        · have : wq W (0 + 2) (4 * (0 + 2)) e q =
              (1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal := if_pos h
          linarith
        · have : wq W (0 + 2) (4 * (0 + 2)) e' q =
              (1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal := if_pos h
          linarith
      exact g2_bound (hlin q) hL1 hδ (fun u hu j hj => ⟨(hchart q u hu j hj).1, (hchart q u hu j hj).2.trans hw⟩)
        τ (hτ q τ hτs) i hi
    · rw [not_or] at hin
      rw [g2_zero (rv_eq_zero _ _ _ _ hin.1) (rv_eq_zero _ _ _ _ hin.2)]
      simp only [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hC (add_nonneg hwe hwe'))) (sq_nonneg L)
  have hsum : ∀ i ≤ 2, Summable ((fun _ q => 2 * (C * (wq W (0 + 2) (4 * (0 + 2)) e q +
      wq W (0 + 2) (4 * (0 + 2)) e' q)) * L ^ 2 : ℕ → Pt ℤ × Finset (Link ℤ) → ℝ) i) := fun i _ =>
    ((((summable_wq W _ _ e).add (summable_wq W _ _ e')).mul_left C).mul_left 2).mul_right _
  obtain ⟨hCD, hder⟩ := YMFlow.Lib.Series.contDiffOn_tsum' Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨0, hball⟩ hgc
    _ hsum hgb
  refine ⟨?_, ?_⟩
  · rw [hF]; exact hCD.contDiffAt (Metric.isOpen_ball.mem_nhds hball)
  · rw [dirDeriv_two]
    rw [hF, hder 2 le_rfl 0 hball]
    have hs2 : Summable fun q : Pt ℤ × Finset (Link ℤ) =>
        iteratedFDeriv ℝ 2 (g2 (W.a q.2) q.2 (translate q.1 U) (rv q.2 q.1 e Y) (rv q.2 q.1 e' Y')) 0 :=
      Summable.of_norm_bounded (hsum 2 le_rfl) fun q => hgb 2 le_rfl q 0 hball
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin 2 → ℝ) ℝ
      (fun i => Pi.single i 1)).map_tsum hs2
    simp only [ContinuousMultilinearMap.apply_apply] at h
    rw [h]
    exact tsum_congr fun q => (hterm_eq_g2 (W.a q.2) q.2 (W.dep q.2) q.1 U e e' Y Y').symm

/-- **The ρ-part of the second derivative**: the finitely many terms whose boxes contain `e` or `e'`. -/
theorem hess_rho (K : Construction N ε) (V U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N)
    (hρ : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)) 0) :
    ContDiffAt ℝ 2 (fun τ : Fin 2 → ℝ => ∑' f : Link ℤ,
      (YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1)
        (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)))⁻¹) -
        YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹))) 0 ∧
    iteratedFDeriv ℝ 2 (fun τ : Fin 2 → ℝ => ∑' f : Link ℤ,
      (YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1)
        (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)))⁻¹) -
        YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹))) 0 (fun i => Pi.single i 1) =
      ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), hterm (gρ K (V f) f.2) (coarseZ K.b f.1) U e e' Y Y' := by
  have hfun : (fun τ : Fin 2 → ℝ => ∑' f : Link ℤ,
      (YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1)
        (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) U)))⁻¹) -
        YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹))) =
      fun τ => ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
        g2 (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)
          (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') τ := by
    funext τ
    rw [tsum_eq_sum (s := Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b)) fun f hf => by
      rw [q_eq_off K U _ (two_off e e' Y Y' τ) f hf, sub_self]]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 := term_two (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K (V f) f.2) (coarseZ K.b f.1) U e e' Y Y' τ
    have h2 := term_two_zero (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) U
    rw [g2, ← h1, h2]
    rfl
  have hc : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), ContDiffAt ℝ 2
      (g2 (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)
        (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y')) 0 := fun f hf =>
    g2_contDiffAt _ _ 0 (by rw [map_zero]; exact hρ f hf)
  rw [hfun]
  refine ⟨ContDiffAt.sum fun f hf => hc f hf, ?_⟩
  rw [iteratedFDeriv_fun_sum_apply hc, sum_apply]
  exact Finset.sum_congr rfl fun f _ =>
    (hterm_eq_g2 (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K (V f) f.2) (coarseZ K.b f.1) U e e' Y Y').symm

/-- **The second derivative of `Φ(·,V)` at `U`** as the sum of the second derivatives of the terms. -/
theorem hess_eq (K : Construction N ε) (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) (e e' : Link ℤ)
    (Y Y' : Lie N)
    (hρ : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)) 0) :
    dirDeriv (fun A => PhiDiffZ K W0 V U (expMul A U)) 0 ![e, e'] ![Y, Y'] =
      ∑' q : Pt ℤ × Finset (Link ℤ), hterm (W0.a q.2) q.1 U e e' Y Y' +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), hterm (gρ K (V f) f.2) (coarseZ K.b f.1) U e e' Y Y' := by
  obtain ⟨hW1, hW2⟩ := hess_W W0.toLocalTerms U e e' Y Y'
  obtain ⟨hR1, hR2⟩ := hess_rho K V U e e' Y Y' hρ
  rw [← hW2, ← hR2, dirDeriv_two, dirDeriv_two]
  unfold PhiDiffZ
  rw [fun_iteratedFDeriv_add_apply hW1 hR1, add_apply]

theorem rB_bJ (S : Finset (Link ℤ)) (p : Pt ℤ) (b : ℕ) (X : Lie N) (k : ℕ) :
    rB S p (bJ b X k) = if k = 1 then rB S p (aT b X) else 0 := by
  unfold bJ; split_ifs <;> rfl

theorem rB_sub (S : Finset (Link ℤ)) (p : Pt ℤ) (A B : Field ℤ (Lie N)) : rB S p (A - B) = rB S p A - rB S p B :=
  rfl

theorem K2_rv (L : YMFlow.Lib.SUChart.Mat N → Lie N) (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (Y : Lie N)
    (d : Field ℤ (Lie N)) : (fun l => K2 L (rv S p e Y l) (rB S p d l)) = rv S p e (K2 L Y (d e)) := by
  funext l
  simp only [rv, rB, atLink, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · exact K2_zero_left L _

end YMFlow.Lib.Taylor
