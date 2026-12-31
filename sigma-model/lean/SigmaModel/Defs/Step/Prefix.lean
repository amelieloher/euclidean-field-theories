module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Defs.Obs.Law
public import SigmaModel.Defs.Reflection.Periods

/-!
# Regular densities through level `j` (paper, L339, L349-L353, L1016-L1024, L1082-L1094, L2141)

"The prefix of length `j` is available": the notion of `IsRegularPrefix` (`Defs/Density.lean`) for
tori with any lattice of periods and for any sequence of grids.

* `StepRules`: what is chosen with `L`, before the cutoffs: the grids, the edge geometry, the
  square symmetries, the five polynomial families of every level.
* `StepScales n`: `L, H, P_cut, D_log` and the number `N` of planned observations. Level `i` has
  `k = N - i` observations left; `s.M i`, `s.u i`, `s.δ i`, `s.ω i` are `M_k, u_k, δ_k, w_k`.
* `TorusChain`: the tori of the levels `0, 1, 2, …`, any finite quotients of the plane.
  `X.IsAdmitted g s C j` is the condition on the periods: the torus of level `i + 1` is the torus of
  the blocks of level `i`, and at every level `i ≤ j` the shortest period is at least `C M`.
* `X.observed g b f i`: the literal output of `i` observations of the density `f`. No factor is
  removed (L2147).
* `K.IsAvailable s β b Y j X`: the densities through level `j` on the tori `X`, started from the
  Gibbs weight `e^{-𝒱}` of (e.law), are regular with the bulk data `Y i`.
* `K.HasPrefix s C β b Y j`: the bulk data `Y` are regular, and *every* chain of tori which admits
  a prefix of length `j` has available densities with these data. This is the statement "with common
  strengths and volume scalars across these periods" (L2147).

The number `w` in the class is a lower bound for the periods, with the meaning "supports in a ball
of radius `w/4` carry the bulk term". `IsAvailable` asks for it at every `w` for which the periods
are at least `w` long; the case of the shortest period is the strongest (`IsRegularDensity.mono`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-! ### Rules and scales -/

/-- The rules of a sequence of regular observations: what is fixed together with `L`, before
`P_cut, D_log, H, β` and the periods. The number of spin components enters nowhere. -/
structure StepRules where
  /-- the grid of the observation from level `i` to level `i + 1` -/
  grid : ℕ → StepGrid
  /-- `c₀, d_*, R_*` and the edge kernels `𝖤_i` -/
  geom : StepGeometry
  /-- the square symmetries of the bulk: `Finset.univ` for the ordinary grid, `turnCodes` after an
  inclined first step -/
  sym : Finset (Bool × Bool × Bool)
  /-- the polynomial families `P^i` of p.step.poly -/
  poly : ℕ → PolyCoef

/-- The scales of L1016-L1024 for `N` planned observations (`h` in t.step). -/
structure StepScales (n : ℕ) where
  /-- `L`; it enters through `γ = (n-2) log L / 2π` only -/
  L : ℕ
  /-- the terminal stiffness -/
  H : ℝ
  /-- `P_cut` -/
  P : ℝ
  /-- `D_log` -/
  D : ℝ
  /-- the number of planned observations -/
  N : ℕ

namespace StepScales

variable {n : ℕ} (s : StepScales n)

/-- `H(k)` at level `i`, `k = N - i` -/
noncomputable def h (i : ℕ) : ℝ := stepH n s.L s.H (s.N - i)

/-- `M_k` at level `i` -/
noncomputable def M (i : ℕ) : ℕ := stepM n s.L s.H (s.N - i)

/-- `p_k` at level `i` -/
noncomputable def p (i : ℕ) : ℝ := stepP n s.L s.H s.P (s.N - i)

/-- `u_k` at level `i` -/
noncomputable def u (i : ℕ) : ℝ := stepU n s.L s.H s.P (s.N - i)

/-- `δ_k` at level `i`, the bound of the smooth errors -/
noncomputable def δ (i : ℕ) : ℝ := stepDelta n s.L s.H s.D (s.N - i)

/-- `w_k` at level `i`, the bound of the signed weights -/
noncomputable def ω (i : ℕ) : ℝ := stepW n s.L s.H s.P (s.N - i)

/-- The interval of the strengths at level `i` (L1021, L2145): `H(k)/2 ≤ b ≤ 2 H(k)`. -/
def InRange (i : ℕ) (b : ℝ) : Prop := s.h i / 2 ≤ b ∧ b ≤ 2 * s.h i

end StepScales

/-! ### Chains of tori -/

/-- A sequence of finite tori, one for each level. The levels after the last one in use are
arbitrary. -/
structure TorusChain where
  /-- the sites at level `i` -/
  Grp : ℕ → Type
  /-- they form a group -/
  [group : ∀ i, AddCommGroup (Grp i)]
  /-- finitely many sites -/
  [fintype : ∀ i, Fintype (Grp i)]
  /-- the periods -/
  per : ∀ i, Periods (Grp i)

attribute [instance] TorusChain.group TorusChain.fintype

namespace TorusChain

variable (X : TorusChain)

/-- The torus of level `i + 1` is the torus of the blocks of level `i < j` (L6652). -/
def IsCompatible (g : ℕ → StepGrid) (j : ℕ) : Prop :=
  ∀ i < j, Periods.IsCoarse (g i) (X.per i) (X.per (i + 1))

/-- **The chain admits a prefix of length `j`** (L350-L353, L1023, L2142-L2146): the levels fit
together and at every level `i ≤ j` the shortest period is at least `C M_{N-i}`. -/
structure IsAdmitted {n : ℕ} (g : ℕ → StepGrid) (s : StepScales n) (C : ℝ) (j : ℕ) : Prop where
  /-- at most the planned number of observations -/
  le : j ≤ s.N
  /-- the levels fit together -/
  compatible : X.IsCompatible g j
  /-- the shortest period -/
  long : ∀ i ≤ j, (X.per i).Long (C * s.M i)

/-- **The literal output of `i` observations** at the strengths `b 0, …, b (i-1)`, started from the
density `f` on the torus of level zero (L327-L332, L762-L772). -/
noncomputable def observed {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (f : Config (X.Grp 0) n → 𝕜) : (i : ℕ) → Config (X.Grp i) n → 𝕜
  | 0 => f
  | i + 1 => (g i).observe (X.per i) (X.per (i + 1)) (b i) (observed g b f i)

/-- The Gibbs weight `e^{-𝒱}` of (e.law) on the torus of level zero (L203-L207). -/
noncomputable def gibbs {n : ℕ} (β : ℝ) (q : Config (X.Grp 0) n) : ℝ :=
  Real.exp (-periodEnergy (X.per 0).proj β q)

end TorusChain

/-! ### Available prefixes -/

namespace StepRules

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (K : StepRules) (s : StepScales n)

/-- **A regular density at level `i`** with strength `b` and bulk data `Y`, on a torus with periods
of length at least `w` (d.obs.density with the bounds `δ_k, w_k` at the exponent 64). -/
def DensityAt {G : Type} [AddCommGroup G] [Fintype G] (i : ℕ) (b : ℝ) (Y : BulkPart 𝕜 n)
    (T : Periods G) (w : ℝ) (f : Config G n → 𝕜) : Prop :=
  T.IsRegularDensity K.geom i K.sym b (K.poly i) Y 8 (s.M i) (s.u i) 64 (s.δ i) (s.ω i) w f

/-- The bulk data at level `i` satisfy the bounds of d.obs.density on the plane. -/
def BulkAt (i : ℕ) (Y : BulkPart 𝕜 n) : Prop :=
  Y.IsRegular K.sym 8 (s.M i) (s.u i) 64 (s.δ i) (s.ω i)

/-- **The densities through level `j` on the tori `X` are regular** with the strengths `b i` and the
bulk data `Y i`: "the prefix of length `j` is available" (L339, L349). -/
def IsAvailable (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (j : ℕ) (X : TorusChain) : Prop :=
  ∀ i ≤ j, ∀ w : ℝ, (X.per i).Long w →
    K.DensityAt s i (b i) (Y i) (X.per i) w (X.observed K.grid b (X.gibbs β) i)

/-- **Regular densities through level `j`, with bulk data common to all periods** (t.step,
L2142-L2147): the bulk data are regular, and every chain of tori which admits a prefix of length `j`
with the constant `C` has available densities. -/
def HasPrefix (C β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (j : ℕ) : Prop :=
  (∀ i ≤ j, K.BulkAt s i (Y i)) ∧
    ∀ X : TorusChain, X.IsAdmitted K.grid s C j → K.IsAvailable s β b Y j X

end StepRules

/-! ### Elementary facts -/

section Facts

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem Periods.Long.mono {T : Periods G} {w w' : ℝ} (h : T.Long w) (hw : w' ≤ w) : T.Long w' :=
  fun z hz hp => hw.trans (h z hz hp)

theorem IsSmallSet.mono {w w' : ℝ} {P : Finset Lattice} (h : IsSmallSet w P) (hw : w ≤ w') :
    IsSmallSet w' P := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x hx => (hc x hx).trans hw⟩

theorem BulkPart.Agrees.mono {D : BulkPart 𝕜 n} {T : Periods G} {w w' : ℝ} {F : TermFamily 𝕜 n G}
    {K : WeightFamily 𝕜 n G} (h : D.Agrees T w F K) (hw : w' ≤ w) : D.Agrees T w' F K :=
  fun P X hP => h P X (hP.mono hw)

theorem TermFamily.IsRegular.mono {F : TermFamily 𝕜 n G} {T : Periods G} {r M : ℕ}
    {u s δ δ' : ℝ} (h : F.IsRegular T r M u s δ) (hδ : δ ≤ δ') : F.IsRegular T r M u s δ' where
  scale_pos := h.scale_pos
  supp := h.supp
  isLocal := h.isLocal
  invariant := h.invariant
  smooth := h.smooth
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    exact ⟨N, h1, fun o S => (h2 o S).trans hδ⟩

theorem WeightFamily.IsRegular.mono {K : WeightFamily 𝕜 n G} {T : Periods G} {M : ℕ}
    {u s κ κ' : ℝ} (h : K.IsRegular T M u s κ) (hκ : κ ≤ κ') : K.IsRegular T M u s κ' where
  scale_pos := h.scale_pos
  measurable := h.measurable
  isLocal := h.isLocal
  active := h.active
  invariant := h.invariant
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    exact ⟨N, h1, fun x S hS => (h2 x S hS).trans hκ⟩

theorem BulkPart.IsRegular.mono {D : BulkPart 𝕜 n} {sym : Finset (Bool × Bool × Bool)} {r M : ℕ}
    {u s δ κ δ' κ' : ℝ} (h : D.IsRegular sym r M u s δ κ) (hδ : δ ≤ δ') (hκ : κ ≤ κ') :
    D.IsRegular sym r M u s δ' κ' where
  smooth := h.smooth.mono hδ
  cover := h.cover.mono hκ
  translate := h.translate
  square := h.square
  affine := h.affine

/-- The class grows with the amplitudes and shrinks with the length of the periods. -/
theorem Periods.IsRegularDensity.mono [Fintype G] {T : Periods G} {S : StepGeometry} {i : ℕ}
    {sym : Finset (Bool × Bool × Bool)} {b : ℝ} {a : PolyCoef} {D : BulkPart 𝕜 n} {r M : ℕ}
    {u s δ κ w δ' κ' w' : ℝ} {f : Config G n → 𝕜}
    (h : T.IsRegularDensity S i sym b a D r M u s δ κ w f) (hδ : δ ≤ δ') (hκ : κ ≤ κ')
    (hw : w' ≤ w) : T.IsRegularDensity S i sym b a D r M u s δ' κ' w' f := by
  obtain ⟨F, K, h1, h2, h3, h4⟩ := h
  exact ⟨F, K, h1.mono hδ, h2.mono hκ, h3.mono hw, h4⟩

/-- A shorter prefix of an admitted one is admitted. -/
theorem TorusChain.IsAdmitted.mono {X : TorusChain} {g : ℕ → StepGrid} {s : StepScales n} {C : ℝ}
    {j j' : ℕ} (h : X.IsAdmitted g s C j) (hj : j' ≤ j) : X.IsAdmitted g s C j' :=
  ⟨hj.trans h.le, fun i hi => h.compatible i (hi.trans_le hj), fun i hi => h.long i (hi.trans hj)⟩

/-- `𝖶` multiplies Euclidean lengths by the side of a block. -/
theorem StepGrid.IsLawful.euclNorm_mat {g : StepGrid} (h : g.IsLawful) (Y : Lattice) :
    euclNorm (g.mat *ᵥ Y) = g.side * euclNorm Y := by
  have h0 : (g.mat *ᵥ Y) 0 = g.re * Y 0 - g.im * Y 1 := by
    simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : (g.mat *ᵥ Y) 1 = g.im * Y 0 + g.re * Y 1 := by
    simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs : ((g.re : ℝ)) ^ 2 + (g.im : ℝ) ^ 2 = (g.side : ℝ) ^ 2 := by exact_mod_cast h.norm_sq
  unfold euclNorm
  rw [h0, h1, ← Real.sqrt_sq (Nat.cast_nonneg g.side : (0 : ℝ) ≤ g.side),
    ← Real.sqrt_mul (sq_nonneg _), ← hs]
  push_cast
  ring_nf

/-- The periods of the torus of the blocks are shorter by the factor `ℓ`, exactly. -/
theorem Periods.IsCoarse.long_iff {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (h : Periods.IsCoarse g T T') (hg : g.IsLawful) (w : ℝ) :
    T.Long (g.side * w) ↔ T'.Long w := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  constructor
  · intro hT Y hY hp
    have h1 := hT (g.mat *ᵥ Y) (fun h0 => hY ?_) ((h _).mpr ⟨Y, hp, rfl⟩)
    · rw [hg.euclNorm_mat] at h1
      exact le_of_mul_le_mul_left h1 hs
    · have h2 : (g.side : ℝ) * euclNorm Y = 0 := by rw [← hg.euclNorm_mat, h0]; simp [euclNorm]
      have h3 : euclNorm Y = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 hs.ne'
        · exact h3
      have h4 : ((Y 0 : ℝ)) ^ 2 + (Y 1 : ℝ) ^ 2 = 0 := by
        rwa [euclNorm, Real.sqrt_eq_zero (by positivity)] at h3
      have h5 : (Y 0 : ℝ) = 0 := by nlinarith [sq_nonneg (Y 0 : ℝ), sq_nonneg (Y 1 : ℝ)]
      have h6 : (Y 1 : ℝ) = 0 := by nlinarith [sq_nonneg (Y 0 : ℝ), sq_nonneg (Y 1 : ℝ)]
      funext μ
      fin_cases μ
      · exact_mod_cast h5
      · exact_mod_cast h6
  · intro hT z hz hp
    obtain ⟨Y, hY, rfl⟩ := (h z).mp hp
    rw [hg.euclNorm_mat]
    exact mul_le_mul_of_nonneg_left (hT Y (fun h0 => hz (by rw [h0, Matrix.mulVec_zero])) hY) hs.le

end Facts

/-! ### The chains in use -/

/-- The torus with sides `t, w` has periods of length at least `min t w`. -/
theorem Periods.long_square (t w : ℕ) (ℓ : ℝ) (ht : ℓ ≤ t) (hw : ℓ ≤ w) :
    (Periods.square t w).Long ℓ := by
  intro z hz hp
  have h0 : (z 0 : ZMod t) = 0 := congrArg Prod.fst hp
  have h1 : (z 1 : ZMod w) = 0 := congrArg Prod.snd hp
  have key : ∀ (m : ℕ) (a : ℤ), (a : ZMod m) = 0 → a ≠ 0 → (m : ℝ) ≤ |(a : ℝ)| := by
    intro m a ha hne
    have h2 := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp ha))
    exact_mod_cast h2
  have hsq : ∀ μ, |(z μ : ℝ)| ≤ euclNorm z := by
    intro μ
    refine Real.abs_le_sqrt ?_
    fin_cases μ
    · simpa using sq_nonneg (z 1 : ℝ)
    · simpa using sq_nonneg (z 0 : ℝ)
  by_cases hz0 : z 0 = 0
  · have hz1 : z 1 ≠ 0 := fun h => hz (by funext μ; fin_cases μ <;> assumption)
    exact hw.trans ((key w _ h1 hz1).trans (hsq 1))
  · exact ht.trans ((key t _ h0 hz0).trans (hsq 0))

/-- **Square and rectangular tori** (L2771): the chain of the tori with sides `t i, w i`. -/
abbrev rectChain (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] : TorusChain where
  Grp i := Site (t i) (w i)
  per i := Periods.square (t i) (w i)

/-- The sides of a rectangular chain are divided by `L` in each step. -/
theorem rectChain_isCompatible (φ : ℝ → ℝ) (L : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)]
    [∀ i, NeZero (w i)] (j : ℕ) (ht : ∀ i < j, t i = L * t (i + 1))
    (hw : ∀ i < j, w i = L * w (i + 1)) :
    (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) j := by
  intro i hi x
  have h0 : ∀ Y : Lattice, (ordinaryGrid φ L).mat *ᵥ Y = fun μ => (L : ℤ) * Y μ := by
    intro Y; funext μ
    fin_cases μ <;>
      simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp : ∀ (a b : ℕ) (z : Lattice), (Periods.square a b).proj z = 0 ↔
      (a : ℤ) ∣ z 0 ∧ (b : ℤ) ∣ z 1 := by
    intro a b z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Prod.ext_iff
  change (Periods.square (t i) (w i)).proj x = 0 ↔
    ∃ Y, (Periods.square (t (i + 1)) (w (i + 1))).proj Y = 0 ∧ x = _
  rw [hp, ht i hi, hw i hi]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![t (i + 1) * a, w (i + 1) * b], (hp _ _ _).mpr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, ?_⟩
    rw [h0]; funext μ
    fin_cases μ
    · simp only [Fin.zero_eta, ha]; push_cast; simp [mul_assoc]
    · simp only [Fin.mk_one, hb]; push_cast; simp [mul_assoc]
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hp _ _ _).mp hY
    rw [h0]
    exact ⟨⟨a, by simp only [ha]; push_cast; ring⟩, ⟨b, by simp only [hb]; push_cast; ring⟩⟩

/-- The side `L^{j-i} w` at level `i` of a square torus with side `w` at level `j`. -/
def towerSide (L w j i : ℕ) : ℕ := L ^ (j - i) * w

instance towerSide_neZero (L w j i : ℕ) [hL : NeZero L] [hw : NeZero w] :
    NeZero (towerSide L w j i) := ⟨mul_ne_zero (pow_ne_zero _ hL.out) hw.out⟩

theorem towerSide_eq_mul (L w : ℕ) {j i : ℕ} (hi : i < j) :
    towerSide L w j i = L * towerSide L w j (i + 1) := by
  unfold towerSide
  rw [show j - i = j - (i + 1) + 1 by omega, pow_succ]; ring

/-- **Rectangles with sides `t, w` at level `j`** are admitted if both sides are long enough at
every level (L350-L353, L2771). For `t = w` this is the condition `IsPrefixSide` of Theorem B. -/
theorem rectChain_isAdmitted {n : ℕ} (φ : ℝ → ℝ) (L t w j : ℕ) [NeZero L] [NeZero t] [NeZero w]
    (s : StepScales n) (C : ℝ) (hj : j ≤ s.N)
    (h : ∀ i ≤ j, C * s.M i ≤ (L : ℝ) ^ (j - i) * t ∧ C * s.M i ≤ (L : ℝ) ^ (j - i) * w) :
    (rectChain (towerSide L t j) (towerSide L w j)).IsAdmitted (fun _ => ordinaryGrid φ L) s C
      j where
  le := hj
  compatible := rectChain_isCompatible φ L _ _ j (fun _ hi => towerSide_eq_mul L t hi)
    fun _ hi => towerSide_eq_mul L w hi
  long i hi := by
    refine Periods.long_square _ _ _ ?_ ?_
    · unfold towerSide; push_cast; exact (h i hi).1
    · unfold towerSide; push_cast; exact (h i hi).2

/-- The torus of any lattice of periods. -/
noncomputable def Periods.ofSubgroup (Γ : AddSubgroup Lattice) : Periods (Lattice ⧸ Γ) where
  proj := QuotientAddGroup.mk' Γ
  lift := Quotient.out
  proj_lift x := Quotient.out_eq x

/-- **Any lattices of periods** (L6643-L6652): the chain of the quotients by `Γ i`. For the inclined
grids `Γ 0 = 𝖶 (Γ 1)` and `Γ i = L (Γ (i + 1))` for `i ≥ 1`. -/
noncomputable abbrev latticeChain (Γ : ℕ → AddSubgroup Lattice) [∀ i, Finite (Lattice ⧸ Γ i)] :
    TorusChain where
  Grp i := Lattice ⧸ Γ i
  fintype _ := Fintype.ofFinite _
  per i := Periods.ofSubgroup (Γ i)

/-- The condition on the lattices of a chain. -/
theorem latticeChain_isCompatible (Γ : ℕ → AddSubgroup Lattice) [∀ i, Finite (Lattice ⧸ Γ i)]
    (g : ℕ → StepGrid) (j : ℕ)
    (h : ∀ i < j, ∀ x, x ∈ Γ i ↔ ∃ Y ∈ Γ (i + 1), x = (g i).mat *ᵥ Y) :
    (latticeChain Γ).IsCompatible g j := by
  have hp : ∀ i (z : Lattice), (Periods.ofSubgroup (Γ i)).proj z = 0 ↔ z ∈ Γ i :=
    fun i z => QuotientAddGroup.eq_zero_iff z
  intro i hi x
  change (Periods.ofSubgroup (Γ i)).proj x = 0 ↔
    ∃ Y, (Periods.ofSubgroup (Γ (i + 1))).proj Y = 0 ∧ x = _
  rw [hp, h i hi]
  exact exists_congr fun Y => and_congr_left fun _ => (hp _ _).symm

/-- The grids of L6652-L6656: an inclined first observation, then ordinary ones. -/
def inclinedFirst (φ : ℝ → ℝ) (L : ℕ) : ℕ → StepGrid
  | 0 => inclinedGrid φ L
  | _ + 1 => ordinaryGrid φ L

end SigmaModel
