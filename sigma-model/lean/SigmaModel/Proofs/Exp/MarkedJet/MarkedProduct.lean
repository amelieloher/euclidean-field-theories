module

public import SigmaModel.Proofs.Exp.MarkedJet.AssignedPower
public import SigmaModel.Proofs.Exp.MarkedJet.CompulsoryJets
public import SigmaModel.Proofs.Exp.MarkedJet.AssignedGain
public import SigmaModel.Proofs.Exp.MarkedJet.Decay
public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential

/-! # MarkedJet: compulsory product differentiation and absorption (L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg
open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : Fin m → G' → Skew n) (V : Config G' n)

private theorem jet_five {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (x : E) (c : ℝ) (f g h k : E → ℝ)
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (hh : ContDiff ℝ r h)
    (hk : ContDiff ℝ r k) :
    jetNorm r (fun z => c * f z * g z * h z * k z) x ≤
      |c| * jetNorm r f x * jetNorm r g x * jetNorm r h x * jetNorm r k x := by
  have h₁ : jetNorm r (fun z => c * f z) x ≤ |c| * jetNorm r f x := by
    simpa [smul_eq_mul] using le_of_eq (jet_smul r x c f hf)
  have h₂ := JetNormMul.proof r (fun z => c * f z) g x
    (contDiff_const.mul hf).contDiffAt hg.contDiffAt
  have h₃ := JetNormMul.proof r (fun z => c * f z * g z) h x
    ((contDiff_const.mul hf).mul hg).contDiffAt hh.contDiffAt
  have h₄ := JetNormMul.proof r (fun z => c * f z * g z * h z) k x
    (((contDiff_const.mul hf).mul hg).mul hh).contDiffAt hk.contDiffAt
  have hg' := JetNormNonneg.proof r g x
  have hh' := JetNormNonneg.proof r h x
  have hk' := JetNormNonneg.proof r k x
  exact h₄.trans (mul_le_mul_of_nonneg_right
    (h₃.trans (mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₁ hg')) hh')) hk')

/-- Differentiation of the exponential costs one fixed power of the budget of the assigned
energy. The window normalization is constant in these derivatives. -/
theorem marked_exponent_jet (C : ℝ) (_hC : 0 < C)
    (hExp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), ContDiffAt ℝ 8 f x →
      jetNorm 8 (Real.exp ∘ f) x ≤ C * Real.exp (f x) *
        (1 + jetNorm 8 (fun z => f z - f x) x) ^ 8)
    (B : ℝ) (hB : 2 ≤ B) (hCB : C ≤ B) (hb : |X.b| ≤ B)
    (a : G' → Option Lattice)
    (hA : JetPower 8 (0 : Fin m → ℝ) B 188
      (fun z => X.assigned {s with V := rotateSpins A z V} a)) :
    jetNorm 8 (fun z => Real.exp (markedExponent X {s with V := rotateSpins A z V} a)) 0 ≤
      Real.exp (markedExponent X {s with V := V} a) * B ^ 1529 := by
  let f := fun z : Fin m → ℝ => X.assigned {s with V := rotateSpins A z V} a
  let g := fun z : Fin m → ℝ => markedExponent X {s with V := rotateSpins A z V} a
  have hg : ContDiff ℝ 8 g := by
    change ContDiff ℝ 8 (fun z : Fin m → ℝ => -X.b * f z -
      ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
        (X.nu s.B s.m x - X.nuFree n (X.T.lift x)))
    exact ((contDiff_const.mul hA.smooth).sub contDiff_const).add contDiff_const
  have he : (fun z => g z - g 0) = fun z => (-X.b) • (f z - f 0) := by
    funext z
    simp only [g, f, markedExponent, smul_eq_mul]
    ring
  have hcenter : jetNorm 8 (fun z => g z - g 0) 0 ≤ 2 * B ^ 189 := by
    rw [he, jet_smul 8 0 _ _ (hA.smooth.sub contDiff_const), abs_neg]
    have hh := (jet_centered 8 0 f hA.smooth).trans
      (mul_le_mul_of_nonneg_left hA.bound zero_le_two)
    refine (mul_le_mul hb hh (JetNormNonneg.proof _ _ _) (by linarith : 0 ≤ B)).trans_eq ?_
    rw [show (189 : ℕ) = 188 + 1 from rfl, pow_succ]
    ring
  have hcenter' : 1 + jetNorm 8 (fun z => g z - g 0) 0 ≤ B ^ 191 := by
    rw [show (191 : ℕ) = 189 + 2 from rfl, pow_add]
    have hB₁ : 1 ≤ B ^ 189 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ B ^ 2 by nlinarith)
      (pow_nonneg (show 0 ≤ B by linarith) 189)]
  have hg0 : g 0 = markedExponent X {s with V := V} a := by
    simp only [g, rotation_zero]
  change jetNorm 8 (Real.exp ∘ g) 0 ≤ _
  refine (hExp g 0 hg.contDiffAt).trans ?_
  have hh := pow_le_pow_left₀
    (add_nonneg zero_le_one (JetNormNonneg.proof 8 (fun z => g z - g 0) 0)) hcenter' 8
  calc
    _ ≤ B * Real.exp (g 0) * (B ^ 191) ^ 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _)) hh
        (by positivity) (by positivity)
    _ = Real.exp (markedExponent X {s with V := V} a) * B ^ 1529 := by
      rw [hg0, ← pow_mul, show (191 * 8 : ℕ) = 1528 by decide,
        show (1529 : ℕ) = 1528 + 1 by decide, pow_succ]
      ring

/-- A fixed-step bound, leaving the selection of the regular-step constants to the assembly. -/
theorem marked_product_jet (B₀ B K C : ℝ) (a : G' → Option Lattice)
    (act : Finset (EdgeOf G)) (hm : ¬ hasOutput s.m)
    (hB₀ : 2 ≤ B₀) (hB : 2 ≤ B) (hC : 0 < C) (hCB : C ≤ B)
    (hExp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), ContDiffAt ℝ 8 f x →
      jetNorm 8 (Real.exp ∘ f) x ≤ C * Real.exp (f x) *
        (1 + jetNorm 8 (fun z => f z - f x) x) ^ 8)
    (hb : |X.b| ≤ B) (hf : (Nat.factorial 8 : ℝ) ≤ B) (_hn : 0 < n) (_hbp : 0 < X.b)
    (hA : JetPower 8 (0 : Fin m → ℝ) B 188
      (fun z => X.assigned {s with V := rotateSpins A z V} a))
    (hchart : ∀ x, JetPower 8 (0 : Fin m → ℝ) B₀ 108 (fun z =>
      X.cutA (X.turnSq (rotateSpins A z V) s.q x) *
        (inner ℝ (X.parent (rotateSpins A z V) x : Amb n) (s.q x))⁻¹))
    (hcut : ∀ x, JetPower 8 (0 : Fin m → ℝ) B₀ 74
      (fun z => X.cutB (X.turnSq (rotateSpins A z V) s.q x)))
    (htest : let N := (s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))).card
      jetNorm 8 (fun z => X.markTests {s with V := rotateSpins A z V} act a) 0 ≤ B₀ ^ (75 * N) ∧
        (X.markTests {s with V := V} act a = 0 →
          jetNorm 8 (fun z => X.markTests {s with V := rotateSpins A z V} act a) 0 = 0))
    (hbare : X.markTests {s with V := V} act a ≠ 0 →
      (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
        Real.exp (markedExponent X {s with V := V} a) ≤
          Real.exp (-X.p ^ 2 / (16 * K) * s.m.card))
    (hdecay : let N := (s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))).card
      let J := ((X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)).card
      let J' := ((X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x)).card
      B ^ 1530 * B₀ ^ (75 * N + 108 * J + 74 * J') ≤
        Real.exp (X.p ^ 2 / (32 * K) * s.m.card)) :
    (Nat.factorial 8 : ℝ) * jetNorm 8 (fun z => X.marked {s with V := rotateSpins A z V} act a) 0 ≤
      Real.exp (-X.p ^ 2 / (32 * K) * s.m.card) := by
  let T := s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))
  let J := (X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)
  let J' := (X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x)
  let c := (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card
  let f := fun z => Real.exp (markedExponent X {s with V := rotateSpins A z V} a)
  let g := fun z => X.markTests {s with V := rotateSpins A z V} act a
  let h := fun z => ∏ x ∈ J, X.cutA (X.turnSq (rotateSpins A z V) s.q x) *
    (inner ℝ (X.parent (rotateSpins A z V) x : Amb n) (s.q x))⁻¹
  let k := fun z => ∏ x ∈ J', X.cutB (X.turnSq (rotateSpins A z V) s.q x)
  have he : (fun z => X.marked {s with V := rotateSpins A z V} act a) =
      fun z => c * f z * g z * h z * k z := by
    rfl
  have hf' : ContDiff ℝ 8 f := by
    change ContDiff ℝ 8 (fun z : Fin m → ℝ => Real.exp
      (-X.b * X.assigned {s with V := rotateSpins A z V} a -
        ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
        ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
          (X.nu s.B s.m x - X.nuFree n (X.T.lift x))))
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul hA.smooth).sub contDiff_const).add contDiff_const)
  have hg' : ContDiff ℝ 8 g := markTests_smooth X A V s act a hm
  have hh' : ContDiff ℝ 8 h := contDiff_prod fun x _ => (hchart x).smooth
  have hk' : ContDiff ℝ 8 k := contDiff_prod fun x _ => (hcut x).smooth
  have hjet := jet_five 8 0 c f g h k hf' hg' hh' hk'
  rw [he]
  by_cases hz : X.markTests {s with V := V} act a = 0
  · have hz' := htest.2 hz
    change jetNorm 8 g 0 = 0 at hz'
    rw [hz', mul_zero, zero_mul, zero_mul] at hjet
    have hh := mul_le_mul_of_nonneg_left hjet (by positivity : 0 ≤ (Nat.factorial 8 : ℝ))
    exact hh.trans (by simpa using Real.exp_nonneg _)
  · have hc₀ : 0 ≤ c :=
      pow_nonneg (inv_nonneg.mpr (MarkedValue.gaussVol_pos _hn _hbp).le) _
    have hfj : jetNorm 8 f 0 ≤ Real.exp (markedExponent X {s with V := V} a) * B ^ 1529 :=
      marked_exponent_jet X s A V C hC hExp B hB hCB hb a hA
    have hgj : jetNorm 8 g 0 ≤ B₀ ^ (75 * T.card) := htest.1
    have hhj : jetNorm 8 h 0 ≤ B₀ ^ (108 * J.card) :=
      jet_prod_power J 8 0 _ B₀ 108 (by linarith) (fun x _ => (hchart x).smooth.contDiffAt)
        (fun x _ => (hchart x).bound)
    have hkj : jetNorm 8 k 0 ≤ B₀ ^ (74 * J'.card) :=
      jet_prod_power J' 8 0 _ B₀ 74 (by linarith) (fun x _ => (hcut x).smooth.contDiffAt)
        (fun x _ => (hcut x).bound)
    rw [abs_of_nonneg hc₀] at hjet
    have hj : jetNorm 8 (fun z => c * f z * g z * h z * k z) 0 ≤
        c * (Real.exp (markedExponent X {s with V := V} a) * B ^ 1529) *
          B₀ ^ (75 * T.card) * B₀ ^ (108 * J.card) * B₀ ^ (74 * J'.card) := by
      refine hjet.trans ?_
      have h₁ := JetNormNonneg.proof 8 f 0
      have h₂ := JetNormNonneg.proof 8 g 0
      have h₃ := JetNormNonneg.proof 8 h 0
      have h₄ := JetNormNonneg.proof 8 k 0
      gcongr
    calc
      _ ≤ (Nat.factorial 8 : ℝ) *
          (c * (Real.exp (markedExponent X {s with V := V} a) * B ^ 1529) *
            B₀ ^ (75 * T.card) * B₀ ^ (108 * J.card) * B₀ ^ (74 * J'.card)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ B * (c * (Real.exp (markedExponent X {s with V := V} a) * B ^ 1529) *
            B₀ ^ (75 * T.card) * B₀ ^ (108 * J.card) * B₀ ^ (74 * J'.card)) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ = (c * Real.exp (markedExponent X {s with V := V} a)) *
          (B ^ 1530 * B₀ ^ (75 * T.card + 108 * J.card + 74 * J'.card)) := by
        rw [show (1530 : ℕ) = 1529 + 1 by decide, pow_succ, pow_add, pow_add]
        ring
      _ ≤ Real.exp (-X.p ^ 2 / (16 * K) * s.m.card) *
          Real.exp (X.p ^ 2 / (32 * K) * s.m.card) :=
        mul_le_mul (hbare hz) hdecay (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SigmaModel.MarkedJets

