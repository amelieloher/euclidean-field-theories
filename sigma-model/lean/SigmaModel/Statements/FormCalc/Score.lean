module

public import SigmaModel.Defs.Cluster.Grid
public import SigmaModel.Defs.FormCalc.Score
public import SigmaModel.Statements.Bg.Forms.Complex
public import SigmaModel.Statements.Bg.Laws.CondTower

/-!
# e.mob.diff, l.mob.score, x.s1415.score, l.scr.score

The score of a rotation (paper, L5405–L5474, L5726–L5762). One lemma serves both sections: the form
(S) with site speeds and a weight on `P`. `ScoreBound` is proved in
`Statements/FormCalc/Assembly.lean` from `RotationDivergence`, `HodgeDifference`, `ScoreLower`,
`ScoreUpper` and `SitePairBounds`; the printed lemma `MobScore` is its case of constant speed, no
weight, and real and imaginary parts added (`Bg.FormComplexify`).

The two trials are the paper's: `f Y` for the resolvent of `ℋ_w` and `½(f_x + f_z) T_xz` for the
minimum. All laws are finite and the pair is that of the smooth field `U^w`, so no regularity is
needed beyond the joint core (`Bg.FormCore`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel.FormCalc

/-- The site energies: `∑_x siteEnergy V x = ‖V‖²`, the pairing of two labels is bounded by the mean
of the squares with any weights, and the square root is a seminorm (used for the sums at L5594 and
L5889). -/
def SitePairBounds.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    (V V' : FormSp 𝕜 ν (p + 1)),
    ∑ x, siteEnergy V x = ‖V‖ ^ 2 ∧ (∀ x, 0 ≤ siteEnergy V x ∧ sitePair V x x = siteEnergy V x) ∧
    (∀ (x y : ι) (a b : ℝ), 2 * (a * b * RCLike.re (sitePair V x y)) ≤
      a ^ 2 * siteEnergy V x + b ^ 2 * siteEnergy V y) ∧
    ∀ (S : Finset ι) (a : ι → ℝ), (∀ x, 0 ≤ a x) →
      √(∑ x ∈ S, a x * siteEnergy (V + V') x) ≤
        √(∑ x ∈ S, a x * siteEnergy V x) + √(∑ x ∈ S, a x * siteEnergy V' x)

/-- The divergence of `∑_x f_x U^w_x` is the score, for every profile that is constant on `P`
(L5412, L5731–L5733, L5762). The speeds cancel. Rotations preserve area, and a simultaneous rotation
on `P` preserves the weight. The profile need not vanish at the boundary: then the bonds to the
exterior contribute. -/
def RotationDivergence.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n : ℕ) (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (P : Set ι) (f : ι → 𝕜) (w : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ x y, c x y = c y x) → ContDiff ℝ ∞ K → (∀ u v, Set.EqOn u v P → K u = K v) →
    (∀ r : Amb n ≃ₗᵢ[ℝ] Amb n, LinearMap.det (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
      ∀ u, K (fun x => r (u x)) = K u) →
    (∀ x ∈ P, ∀ y ∈ P, f x = f y) → (∀ x, w x ≠ 0) → A.transpose = -A →
    let ν := scoreLaw β c g K
    let V := rotArr (fun x => f x / (w x : 𝕜)) fun _ => A
    let S := fun q => rotScore β c g f A (ambient q)
    IsClass (cls ν V) V ∧ IsClass (funCls ν S) (fun q => funArr (S q)) ∧
      Bg.GraphAdjoint (extGraph 𝕜 ν w 0) (cls ν V) (funCls ν S)

/-- The trial `f Y` (L5432–L5440): with `(Y, T)` the pair of `U^w` and `b = ⟨f²U^w, Y⟩`, the
resolvent of `ℋ_w` at `fU^w` is at least `b` minus the sum over the bonds. The term
`d_w δ_w U^w` of the equation for `Y` has only labels at which `f` vanishes. -/
def ScoreLower.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ), 2 ≤ n → ∀ (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (P : Set ι) (f s : ι → ℝ), IsScoreData β c g K P f s →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
    let ν := scoreLaw β c g K
    let w := fun x => s x / √β
    let m := minPair (extGraph ℝ ν w 1) (cls ν (rotArr (fun x => (w x)⁻¹) fun _ => A))
    ⟪cls ν (rotArr (fun x => f x ^ 2 / w x) fun _ => A), m.fst⟫_ℝ -
        (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair m.fst x y) / 2 ≤
      ‖minPair (F := PairSp ℝ ν 0) (hodgeGraph ℝ ν w 0)
        (cls ν (rotArr (fun x => f x / w x) fun _ => A))‖ ^ 2

/-- The trial `C_xz = ½(f_x + f_z) T_xz` (L5442–L5465): the minimum at `fU^w` is at most `b` plus
the sum over the bonds. It uses `d_w T = 0`, that `d_w U^w` has equal site labels, and the mixed
terms of `Bg.SiteSplit` in degree two. -/
def ScoreUpper.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ), 2 ≤ n → ∀ (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (P : Set ι) (f s : ι → ℝ), IsScoreData β c g K P f s →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
    let ν := scoreLaw β c g K
    let w := fun x => s x / √β
    let m := minPair (extGraph ℝ ν w 1) (cls ν (rotArr (fun x => (w x)⁻¹) fun _ => A))
    ‖minPair (extGraph ℝ ν w 1) (cls ν (rotArr (fun x => f x / w x) fun _ => A))‖ ^ 2 ≤
      ⟪cls ν (rotArr (fun x => f x ^ 2 / w x) fun _ => A), m.fst⟫_ℝ +
        (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair m.snd x y) / 2

/-- Form (S) of the score lemma, l.scr.score with its sharper middle bound. The left side is
`⟨S, (1 + ℒ_w)⁻¹S⟩` for `S = S_A(f)`. The sums are over ordered pairs, so every bond counts twice:
`½ ∑_{x,y}` is the sum over bonds. -/
def ScoreBound.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ), 2 ≤ n → ∀ (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (P : Set ι) (f s : ι → ℝ), IsScoreData β c g K P f s →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
    let ν := scoreLaw β c g K
    let w := fun x => s x / √β
    let U := cls ν (rotArr (𝕜 := ℝ) (fun x => (w x)⁻¹) fun _ => A)
    let m := minPair (extGraph ℝ ν w 1) U
    let S := funCls ν fun q => rotScore (𝕜 := ℝ) β c g f A (ambient q)
    ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 ≤
      (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) *
        (sitePair m.fst x y + sitePair m.snd x y)) / 2 ∧
    ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 ≤
      (∑ x, ∑ y, c x y * (f x - f y) ^ 2 *
        (s x ^ 2 * labelCost w U x + s y ^ 2 * labelCost w U y)) / 4

/-- l.mob.score as printed (L5413–L5422), for every exterior configuration and complex profiles. The
left side is `⟨S, (1 + ℒ_Q/μ)⁻¹S⟩` with `μ = β/h²`. The site costs are those of the pair of the real
field `U_A`. -/
def MobScore.Stmt : Prop :=
  ∀ (n t w : ℕ), 2 ≤ n → ∀ (β h : ℝ), 0 < β → 0 < h → ∀ (Q : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    ∀ f : Q → ℂ, (∀ x : Q, (x : Site t w) ∈ screenInnerBoundary Q → f x = 0) →
    let ν := condLaw β Q η
    let c := bondCount (Subtype.val : Q → Site t w)
    let S := funCls ν fun q => rotScore β c (Bg.exteriorField Q η) f A (ambient q)
    let e := labelCost (fun _ => h / √β)
      (cls ν (rotArr (𝕜 := ℝ) (fun _ : Q => 1) fun _ => A))
    Bg.GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) (cls ν (rotArr f fun _ => A)) S ∧
    ‖minPair (extGraph ℂ ν (fun _ => h / √β) 0) S‖ ^ 2 ≤
      β * ((∑ x, ∑ y, c x y * ‖f x - f y‖ ^ 2 * ((e x + e y) / 2)) / 2)

end SigmaModel.FormCalc
