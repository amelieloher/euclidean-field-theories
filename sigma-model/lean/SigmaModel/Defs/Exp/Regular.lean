module

public import SigmaModel.Defs.Exp.Weight
public import SigmaModel.Defs.Scales

/-!
# Regular steps and the order of the constants (paper, L1302-L1311, L1336-L1337)

* `StepClass`: what is fixed before `L`: the constants of the grids, forms and kernels, and
  `c₀, d_*, R_*`.
* `StepData.IsRegular`: the grid has side `L` or `5L`, the kernels are those of a regular step, the
  polynomials have bounded norms, and the scales are those of `k ≥ 1` remaining observations.
* `StepOn.IsRegular`: the tori fit together, their periods are at least `C_L M'` blocks, and the
  input has exponent `32` and amplitudes `δ ≤ g⁴`, `κ ≤ e^{-p^{1/4}}`.
  The disk version allows `κ ≤ e^{-p^{1/4}/2}` for the complex estimates of L6976–L6982.
* `Uniformly n Cl Q`: "for every regular step `Q` holds with a power `m` and a constant `K = C_L`".
  The order of the constants is: the power, `L₀` and the threshold for `P_cut`; then `L`;
  the norms of the polynomials; `W`; `K_L`; then `C_L`; then `P_cut`; then `H`. `D_log` enters
  through `δ ≤ g⁴` only. All bounds are uniform in `k`, in the strength, the level and the periods.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The constants which are fixed before `L`. -/
structure StepClass where
  /-- bounds of the weights of a block -/
  A : ℕ → ℝ
  /-- the class of the quadratic forms -/
  F : FormClass
  /-- `c₀` -/
  c₀ : ℝ
  /-- the rate of the kernels -/
  c : ℝ
  /-- the bound of the kernels -/
  B : ℝ
  /-- `d_*` -/
  d : ℝ
  /-- `R_*` -/
  R : ℝ

/-- The conditions on `c₀, d_*, R_*` (L932-L946, L1032-L1036). -/
structure StepClass.IsValid (Cl : StepClass) : Prop where
  /-- positive -/
  d_pos : 0 < Cl.d
  /-- small against `c₀` -/
  d_lt : Cl.d < Cl.c₀ / 16
  /-- below one -/
  c₀_lt : Cl.c₀ < 1
  /-- positive rate -/
  c_pos : 0 < Cl.c
  /-- positive bound -/
  B_pos : 0 < Cl.B
  /-- the masks are wider than the kernels -/
  radius : 2 * √2 ≤ Cl.c * Cl.R

/-- **The data of a regular step** (L1302-L1311) with `k ≥ 1` remaining observations. -/
structure StepData.IsRegular (X : StepData) (Cl : StepClass) (n L : ℕ) (σ : ℕ → ℕ → ℝ)
    (a W Kc P H : ℝ) (k : ℕ) : Prop where
  /-- the kernels, with the exchange of the axes if the bulk has all symmetries of the square -/
  kernels : ∃ (ε : ℕ → EdgeCoef) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
    X.S = StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R ε ∧
      X.O.IsRegularStep X.g Cl.A Cl.F Cl.c₀ Cl.c Cl.B κ C (ε X.lvl) (ε (X.lvl + 1)) ∧
      (X.sym = Finset.univ → X.g.IsReflective ∧ X.O.IsSwapCovariant ∧ (ε X.lvl).swap = ε X.lvl ∧
        (ε (X.lvl + 1)).swap = ε (X.lvl + 1))
  /-- the ordinary or the inclined grid -/
  side : X.g.side = L ∨ X.g.side = 5 * L
  /-- the symmetries of the bulk -/
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes
  /-- the norms of the polynomials -/
  coef : CoefBound X.poly σ a
  /-- the strength -/
  strength : stepH n L H k / 2 ≤ X.b ∧ X.b ≤ 2 * stepH n L H k
  /-- `M = M_k`, `M' = M_{k-1}` -/
  scaleM : X.M = stepM n L H k ∧ X.M' = stepM n L H (k - 1)
  /-- `p = p_k` -/
  scaleP : X.p = stepP n L H P k
  /-- `u = u_k`, `u' = u_{k-1}` -/
  scaleU : X.u = stepU n L H P k ∧ X.u' = stepU n L H P (k - 1)
  /-- the constant of the block profiles -/
  scaleW : X.W = W
  /-- the constant of the chart cutoffs -/
  scaleK : X.Kc = Kc

/-- The cover cap of the regular step and the enlarged disk cap used at L6976–L6982. -/
noncomputable def StepData.coverCap (X : StepData) : Bool → ℝ
  | false => Real.exp (-X.p ^ (1 / 4 : ℝ))
  | true => Real.exp (-X.p ^ (1 / 4 : ℝ) / 2)

/-- **A regular step on tori** with input amplitudes `δ, κ`, for `r` derivatives.
The optional disk parameter enlarges the cover cap for the complex estimates of Section 16. -/
structure StepOn.IsRegular {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G') (r : ℕ) (K δ κ : ℝ)
    (disk : Bool := false) : Prop where
  /-- the torus of the blocks -/
  coarse : Periods.IsCoarse X.g X.T X.T'
  /-- the sides `l ≥ C_L M'` -/
  long : X.T'.Long (K * X.M')
  /-- at most eight derivatives -/
  order : r ≤ 8
  /-- the smooth errors -/
  smooth : X.F.IsRegular X.T r X.M X.u 32 δ
  /-- the signed weights -/
  cover : X.K.IsRegular X.T X.M X.u 32 κ
  /-- `δ ≤ g⁴` -/
  small : 0 ≤ δ ∧ δ ≤ (X.b ^ 2)⁻¹
  /-- The cap for the signed input weights. -/
  small' : 0 ≤ κ ∧ κ ≤ X.toStepData.coverCap disk

/-- Ordinary regularity supplies the larger disk cap. -/
theorem StepOn.IsRegular.widen {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {r : ℕ} {K δ κ : ℝ}
    (h : X.IsRegular r K δ κ) : X.IsRegular r K δ κ true := by
  refine ⟨h.coarse, h.long, h.order, h.smooth, h.cover, h.small, h.small'.1, ?_⟩
  refine h.small'.2.trans (Real.exp_le_exp.2 ?_)
  have hp : 0 ≤ X.p ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 X.p with hp | hp
    · exact Real.rpow_nonneg hp _
    · rw [Real.rpow_def_of_neg hp, show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring,
        Real.cos_pi_div_four]
      positivity
  linarith

/-- `Q m K X` holds for all regular steps `X`, with a power `m` which does not depend on `L`, and
with a constant `K = C_L`. -/
def Uniformly (n : ℕ) (Cl : StepClass) (Q : ℕ → ℝ → StepData → Prop) : Prop :=
  ∃ (m L₀ : ℕ) (P₀ : ℝ), ∀ L : ℕ, L₀ ≤ L → ∀ (σ : ℕ → ℕ → ℝ) (a : ℝ), ∃ W₀ : ℝ, 1 ≤ W₀ ∧
    ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kc : ℝ, K₀ ≤ Kc → ∃ K : ℝ, 1 ≤ K ∧
      ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, 1 ≤ k → ∀ X : StepData,
        X.IsRegular Cl n L σ a W Kc P H k → Q m K X

/-- A regular-step estimate with a prescribed lower threshold for the block scale (L1306–L1311). -/
def UniformlyFrom (L₀ : ℕ) (n : ℕ) (Cl : StepClass) (Q : ℕ → ℝ → StepData → Prop) : Prop :=
  ∃ (m : ℕ) (P₀ : ℝ), ∀ L : ℕ, L₀ ≤ L → ∀ (σ : ℕ → ℕ → ℝ) (a : ℝ), ∃ W₀ : ℝ, 1 ≤ W₀ ∧
    ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kc : ℝ, K₀ ≤ Kc → ∃ K : ℝ, 1 ≤ K ∧
      ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, 1 ≤ k → ∀ X : StepData,
        X.IsRegular Cl n L σ a W Kc P H k → Q m K X

/-- For every requested decay power or moment, with a single lower threshold for `L`.
The power of `X_*` can depend on the request and is fixed before `L`. -/
def UniformlyForAccuracy (n : ℕ) (Cl : StepClass)
    (Q : ℕ → ℕ → ℝ → StepData → Prop) : Prop :=
  ∃ L₀, ∀ A, UniformlyFrom L₀ n Cl (Q A)

/-- Use an estimate with its given lower threshold. -/
theorem UniformlyFrom.toUniformly {L₀ n Cl Q} (h : UniformlyFrom L₀ n Cl Q) :
    Uniformly n Cl Q := by
  obtain ⟨m, P₀, h⟩ := h
  exact ⟨m, L₀, P₀, h⟩

/-- Forget the common lower threshold when only one accuracy is required. -/
theorem UniformlyForAccuracy.atAccuracy {n Cl Q} (h : UniformlyForAccuracy n Cl Q) (A : ℕ) :
    Uniformly n Cl (Q A) := by
  obtain ⟨L₀, h⟩ := h
  obtain ⟨m, P₀, h⟩ := h A
  exact ⟨m, L₀, P₀, h⟩

/-- A single-accuracy estimate holds at its original lower threshold. -/
theorem Uniformly.exists_from {n Cl Q} (h : Uniformly n Cl Q) :
    ∃ L₀, UniformlyFrom L₀ n Cl Q := by
  obtain ⟨m, L₀, P₀, h⟩ := h
  exact ⟨L₀, m, P₀, h⟩

/-- Raising the lower threshold preserves the estimate. -/
theorem UniformlyFrom.raise {L₀ L₁ n Cl Q} (h : UniformlyFrom L₀ n Cl Q)
    (hle : L₀ ≤ L₁) : UniformlyFrom L₁ n Cl Q := by
  obtain ⟨m, P₀, h⟩ := h
  exact ⟨m, P₀, fun L hL => h L (hle.trans hL)⟩

/-- The scale `X_*` is at least one and the strength is large. These two facts and the monotonicity
of powers are what `Uniformly.and` needs. -/
structure StepData.IsNormal (X : StepData) : Prop where
  /-- `X_* ≥ 1` -/
  big : 1 ≤ X.big
  /-- `b ≥ 1` -/
  strength : 1 ≤ X.b

/-- A property is monotone in the power and in the constant. -/
def IsMonotoneBound (Q : ℕ → ℝ → StepData → Prop) : Prop :=
  ∀ (m m' : ℕ) (K K' : ℝ) (X : StepData), X.IsNormal → m ≤ m' → 1 ≤ K → K ≤ K' → Q m K X → Q m' K' X

theorem StepData.IsRegular.isNormal {X : StepData} {Cl : StepClass} {n L : ℕ} {σ : ℕ → ℕ → ℝ}
    {a W Kc P H : ℝ} {k : ℕ} (h : X.IsRegular Cl n L σ a W Kc P H k) (hn : 2 ≤ n) (hL : 1 ≤ L)
    (hH : 2 ≤ H) : X.IsNormal := by
  have hγ : 0 ≤ stiffGamma n L * (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    have := Real.pi_pos
    unfold stiffGamma
    positivity
  have hs : 2 ≤ stepH n L H k := by unfold stepH; linarith
  have hp : 0 ≤ stepP n L H P k := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  refine ⟨?_, by linarith [h.strength.1]⟩
  have hM : (0 : ℝ) ≤ X.M := Nat.cast_nonneg _
  have := h.scaleP
  unfold StepData.big
  linarith

/-- A consequence, step by step. -/
theorem UniformlyFrom.mono {L₀ n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop} (hn : 2 ≤ n)
    (hL₀ : 1 ≤ L₀) (h : UniformlyFrom L₀ n Cl Q)
    (hQ : ∀ m K X, 1 ≤ K → X.IsNormal → Q m K X → Q' m K X) :
    UniformlyFrom L₀ n Cl Q' := by
  obtain ⟨m, P₀, h⟩ := h
  refine ⟨m, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  exact ⟨max H₀ 2, fun H hH k hk X hX => hQ m K X hK
    (hX.isNormal hn (hL₀.trans hL) (le_trans (le_max_right _ _) hH))
    (h H (le_trans (le_max_left _ _) hH) k hk X hX)⟩

/-- Two monotone bounds hold together with one power and one constant. -/
theorem UniformlyFrom.and {L₀ n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop} (hn : 2 ≤ n)
    (hL₀ : 1 ≤ L₀) (h : UniformlyFrom L₀ n Cl Q)
    (h' : UniformlyFrom L₀ n Cl Q') (hQ : IsMonotoneBound Q)
    (hQ' : IsMonotoneBound Q') : UniformlyFrom L₀ n Cl fun m K X => Q m K X ∧ Q' m K X := by
  obtain ⟨m, P₀, h⟩ := h
  obtain ⟨m', P₀', h'⟩ := h'
  refine ⟨max m m', max P₀ P₀', fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  obtain ⟨W₀', -, h'⟩ := h' L hL σ a
  refine ⟨max W₀ W₀', le_max_of_le_left hW₀, fun W hW => ?_⟩
  simp only [max_le_iff] at hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW.1
  obtain ⟨K₀', -, h'⟩ := h' W hW.2
  refine ⟨max K₀ K₀', le_max_of_le_left hK₀, fun Kc hKc => ?_⟩
  simp only [max_le_iff] at hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc.1
  obtain ⟨K', hK', h'⟩ := h' Kc hKc.2
  refine ⟨max K K', le_max_of_le_left hK, fun P hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨H₀, h⟩ := h P hP.1
  obtain ⟨H₀', h'⟩ := h' P hP.2
  refine ⟨max (max H₀ H₀') 2, fun H hH k hk X hX => ?_⟩
  simp only [max_le_iff] at hH
  have hX' := hX.isNormal hn (hL₀.trans hL) hH.2
  exact ⟨hQ _ _ _ _ X hX' (le_max_left _ _) hK (le_max_left _ _) (h H hH.1.1 k hk X hX),
    hQ' _ _ _ _ X hX' (le_max_right _ _) hK' (le_max_right _ _) (h' H hH.1.2 k hk X hX)⟩

/-- A consequence, step by step. -/
theorem Uniformly.mono {n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop} (hn : 2 ≤ n)
    (h : Uniformly n Cl Q) (hQ : ∀ m K X, 1 ≤ K → X.IsNormal → Q m K X → Q' m K X) :
    Uniformly n Cl Q' := by
  obtain ⟨L₀, h⟩ := h.exists_from
  exact ((h.raise (le_max_left _ _)).mono hn (le_max_right _ _) hQ).toUniformly

/-- Two monotone bounds hold together with one power and one constant. -/
theorem Uniformly.and {n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop} (hn : 2 ≤ n)
    (h : Uniformly n Cl Q) (h' : Uniformly n Cl Q') (hQ : IsMonotoneBound Q)
    (hQ' : IsMonotoneBound Q') : Uniformly n Cl fun m K X => Q m K X ∧ Q' m K X := by
  obtain ⟨L₀, h⟩ := h.exists_from
  obtain ⟨L₁, h'⟩ := h'.exists_from
  let L := max (max L₀ L₁) 1
  have hL₀ : L₀ ≤ L := (le_max_left L₀ L₁).trans (le_max_left _ _)
  have hL₁ : L₁ ≤ L := (le_max_right L₀ L₁).trans (le_max_left _ _)
  exact ((h.raise hL₀).and hn (le_max_right _ _) (h'.raise hL₁) hQ hQ').toUniformly

/-! ### Derivatives in the output spins -/

/-- `|f|_r ≤ N` at the output `V` (L1336, L1538): all mixed derivatives of order at most `r` in
rotation directions which are bounded by `u` at each site are at most `N`, and `f` is `r` times
continuously differentiable along every finite family of rotations. The values are in any normed
space. -/
def JetAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : Type} {n : ℕ} (r : ℕ) (u : ℝ)
    (f : Config G n → W) (V : Config G n) (N : ℝ) : Prop :=
  (∀ (m : ℕ) (A : Fin m → G → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0) ∧
    ∀ m ≤ r, ∀ A : Fin m → G → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z V)) 0 fun j => Pi.single j 1‖ ≤ N

/-- Jets for an exponentially localized function on the plane (L1336, L1378–L1403).
Smoothness is tested along polynomially growing fields. The quantitative bound uses uniformly
scaled directions, as in `JetAt`. The anchored directions also have a quantitative bound,
for the use of the prediction remainder at L1831–L1840. -/
def PolynomialJetAt {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (o : G) (r : ℕ) (u : ℝ) (f : Config G n → Amb n)
    (V : Config G n) (B : ℝ) : Prop :=
  (∀ (j : ℕ) (A : Fin j → G → Skew n),
    (∃ (C : ℝ) (d : ℕ), ∀ i x v,
      ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        C * (1 + (T.graphDist x o : ℝ)) ^ d * ‖v‖) →
    ContDiffAt ℝ r (fun z : Fin j → ℝ => f (rotateSpins A z V)) 0) ∧
  (∀ j ≤ r, ∀ A : Fin j → G → Skew n,
    (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
    ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0
      (fun i => Pi.single i 1)‖ ≤ B) ∧
  ∀ j ≤ r, ∀ A : Fin j → G → Skew n,
    (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
    ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0
      (fun i => Pi.single i 1)‖ ≤ B

end SigmaModel


