module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Centre
public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Chord
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Stiff.WallDerivatives.Profile

/-! # PenaltyPairMoments: the polynomial site envelope, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments.Endpoints

open Compact Stiff ConditionalTaylor ConditionalConvexity ConditionalWallDerivatives Set
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ} (A : Endpoints g d)

@[expose] def siteRead (x : g.X) : Phase g d →L[ℝ] Amb d :=
  (ConditionalConvexity.siteL x).comp (ContinuousLinearMap.snd ℝ _ _)

theorem siteRead_apply (x : g.X) (p : Phase g d) : siteRead x p = euclidSite p.2 x := rfl

@[expose] def chord (x : g.X) (p : Phase g d) : ℝ :=
  radialChord A.D.radial (euclidSite p.2 x) (A.centre x p)

@[expose] def siteTerm (N : ℕ) (x : g.X) (p : Phase g d) : ℝ :=
  siteProfile A.D.tests A.D.penCut A.D.wallCut N A.D.b (A.chord x p)

@[expose] def wallValue (N : ℕ) (x : g.X) (z : EuclidCoords g.X d) : ℝ :=
  1 + wallApprox A.D.tests A.D.wallCut N (A.chord x (A.base z))

theorem centre_independent (x : g.X) (θ : PairLabel g d → ℝ) (z : EuclidCoords g.X d) :
    A.centre x (θ,z) = A.centre x (θ,0) := rfl

theorem siteRead_dj {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)}
    {hU : IsOpen U} {hp : A.base z ∈ U} {ls : List (Label g d)} :
    (A.jets x z U hU hp ls).DJ (g.index x) 8 (siteRead x) 0 1 0 := by
  refine JetData.DJ_clm (siteRead x) zero_le_one fun i => ?_
  change ‖siteRead x (directions (A.scale x) (ls.get i))‖ ≤
    1 * (1 : ℝ)^((0 : ℤ)-1) * Real.exp (-A.r * siteDist (g.index x) (labelBlock x (ls.get i)))
  rw [one_zpow, one_mul]
  rcases hi : ls.get i with (_ | c) | ⟨y,k⟩
  · simp [siteRead, directions, markScale, EuclidRecursion.jetDirection, Real.exp_nonneg]
  · simp [siteRead, directions, markScale, EuclidRecursion.jetDirection, Real.exp_nonneg]
  · by_cases h : y = x
    · subst y
      have hv : euclidSite (Pi.single (x,k) 1) x = EuclideanSpace.single k 1 := by
        ext l
        change (Pi.single (x,k) 1 : EuclidCoords g.X d) (x,l) =
          (EuclideanSpace.single k (1 : ℝ)).ofLp l
        simp [Pi.single, Function.update_apply, EuclideanSpace.single, PiLp.single, eq_comm]
      simp [siteRead_apply, directions, markScale, EuclidRecursion.jetDirection, labelBlock,
        siteDist, hv]
    · have hv : euclidSite (Pi.single (y,k) 1) x = 0 := by
        ext l
        exact Pi.single_eq_of_ne (by exact fun hp' => h (congrArg Prod.fst hp').symm) _
      simp [siteRead_apply, directions, markScale, EuclidRecursion.jetDirection, hv,
        Real.exp_nonneg]

theorem site_eq_penalty (N : ℕ) (p : Phase g d) (hDt : A.D.tests.Valid)
    (hp₀ : ∀ y, shiftedField A.V₀ p.1 y ≠ 0) (hp₁ : ∀ y, shiftedField A.V₁ p.1 y ≠ 0) :
    A.D.pairPenalty A.V₀ A.V₁ A.E₀ A.E₁ N p.1 p.2 = ∑ x, A.siteTerm N x p := by
  unfold ConditionalData.pairPenalty
  rw [normalizedExtension, dite_eq_left hp₀, normalizedExtension, dite_eq_left hp₁]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [siteTerm, siteProfile_eq hDt, chord, centre, A.coord_eq _ _ hp₀, A.coord_eq _ _ hp₁]

/-- A common neighbourhood for all fine coordinates and a weighted site estimate there. -/
theorem site_jets {n : ℕ} {M C Γ : ℝ}
    {x : g.X} {U : Set (PairLabel g d → ℝ)} (hU : IsOpen U) (hp : pairPoint g d A.t ∈ U)
    (hcoord : ∀ z ls, (A.jets x z (U ×ˢ univ) (hU.prod isOpen_univ) ⟨hp, trivial⟩ ls).Bd
      (g.index x) 8 (A.centre x) 0 M 0)
    (hsmall : ∀ θ ∈ U, ‖A.centre x (θ,0)‖ < 1/2)
    (hchord : ∀ {Q : JetData (Phase g d) g.Y} {x : g.Y} {v w : Phase g d → Amb d},
      Q.Bd x 8 v 0 M 0 → (∀ p ∈ Q.U, ‖v p‖ < 1/2) →
      ContDiffOn ℝ (⊤ : ℕ∞) w Q.U → Q.DJ x 8 w 0 1 0 →
      Q.Bd x 8 (fun p => radialChord A.D.radial (w p) (v p)) 0 (C*(1+‖w Q.p‖)^n) 0)
    (hΓ : 0 ≤ Γ) (hb : 1 ≤ A.D.b) (hDt : A.D.tests.Valid)
    (hprof : ∀ (N : ℕ) (s : ℝ) (m : ℕ), 1 ≤ m → m ≤ 8 →
      |iteratedDeriv m (siteProfile A.D.tests A.D.penCut A.D.wallCut N A.D.b) s| ≤
        Γ * (1 + wallApprox A.D.tests A.D.wallCut N s)^9)
    (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (A.siteTerm N x) (U ×ˢ univ) ∧
    ∀ z (ls : List (Label g d)),
      (A.jets x z (U ×ˢ univ) (hU.prod isOpen_univ) ⟨hp, trivial⟩ ls).DJ (g.index x) 8
        (A.siteTerm N x) 0 (JetData.compConst 8 Γ C *
          (1+‖euclidSite z x‖)^(8*n) * A.wallValue N x z ^ 9) 0 := by
  let Φ := siteProfile A.D.tests A.D.penCut A.D.wallCut N A.D.b
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_twicePrim (site_density hDt A.D.penCut A.D.wallCut N (by linarith)).smooth
  have hch (z : EuclidCoords g.X d) (ls : List (Label g d)) :=
    hchord (hcoord z ls) (fun p hp' => by
      change ‖A.centre x (p.1,p.2)‖ < 1/2
      rw [A.centre_independent]
      exact hsmall p.1 hp'.1)
      (siteRead x).contDiff.contDiffOn (A.siteRead_dj (ls := ls))
  refine ⟨hΦ.comp_contDiffOn (hch 0 []).smooth, fun z ls => ?_⟩
  let B := 1+‖euclidSite z x‖
  let W := A.wallValue N x z
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hW : 0 ≤ W := add_nonneg zero_le_one (wall_nonneg hDt _ _ _)
  have hA := scalar_profile_dj (hch z ls) hΦ (mul_nonneg hΓ (pow_nonneg hW 9))
    (fun m hm hm8 => hprof N _ m hm hm8)
  refine hA.mono le_rfl le_rfl (JetData.compConst_nonneg (by positivity) _) ?_
  have hmax : max 1 (C*B^n) ≤ max 1 C * B^n :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hB))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold JetData.compConst
  calc
    _ ≤ (∑ a ∈ Finset.range 9, (Fintype.card (OrderedFinpartition a) : ℝ)) *
        (Γ * W^9) * (max 1 C * B^n)^8 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax _) (by positivity)
    _ = _ := by
      change _ = _ * Γ * max 1 C ^ 8 * B^(8*n) * W^9
      rw [mul_pow, ← pow_mul, Nat.mul_comm n 8]
      ring


/-- Site envelopes on parameter neighbourhoods for the two-field potential. -/
structure SiteEstimates (N n : ℕ) (H : ℝ) where
  U : g.X → Set (PairLabel g d → ℝ)
  openU : ∀ x, IsOpen (U x)
  baseU : ∀ x, pairPoint g d A.t ∈ U x
  nonzero : ∀ x θ, θ ∈ U x → ∀ y,
    shiftedField A.V₀ θ y ≠ 0 ∧ shiftedField A.V₁ θ y ≠ 0
  smooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (A.siteTerm N x) (U x ×ˢ univ)
  bound : ∀ x z (ls : List (Label g d)),
    (A.jets x z (U x ×ˢ univ) ((openU x).prod isOpen_univ) ⟨baseU x, trivial⟩ ls).DJ
      (g.index x) 8 (A.siteTerm N x) 0
      (H * (1+‖euclidSite z x‖)^n * A.wallValue N x z ^ 9) 0

theorem site_estimates {K ac C Γ M H : ℝ} {j n : ℕ}
    (hloc : g.LocalCentres A.D.tests.τ j A.D.centres)
    (hjet : g.CentreJetBound (4*A.D.tests.τ) K ac A.D.centres 8) (hac : 0 < ac)
    (hV₀ : A.V₀ ∈ chart (4*A.D.tests.τ)) (hV₁ : A.V₁ ∈ chart (4*A.D.tests.τ))
    (hframe : A.FrameBounds C) (hτ : A.D.tests.τ ≤ 1)
    (hsmall : ∀ x z, ‖A.centre x (A.base z)‖ < 1/2)
    (hM : let Cs := max 1 |K| * Real.exp (A.r * (16*j))
      let Cd := 2 * Real.exp (A.r * (2*j)) * Cs
      let Cf := 2*(1+C)
      d * (2^8 * Cf * Cs) + 2^8 * (d * (2^8 * Cf * Cs + 2^8 * Cf * Cd)) = M)
    (hchord : ∀ {Q : JetData (Phase g d) g.Y} {x : g.Y} {v w : Phase g d → Amb d},
      Q.Bd x 8 v 0 M 0 → (∀ p ∈ Q.U, ‖v p‖ < 1/2) →
      ContDiffOn ℝ (⊤ : ℕ∞) w Q.U → Q.DJ x 8 w 0 1 0 →
      Q.Bd x 8 (fun p => radialChord A.D.radial (w p) (v p)) 0 (H*(1+‖w Q.p‖)^n) 0)
    (hΓ : 0 ≤ Γ) (hb : 1 ≤ A.D.b) (hDt : A.D.tests.Valid)
    (hprof : ∀ (N : ℕ) (s : ℝ) (m : ℕ), 1 ≤ m → m ≤ 8 →
      |iteratedDeriv m (siteProfile A.D.tests A.D.penCut A.D.wallCut N A.D.b) s| ≤
        Γ * (1 + wallApprox A.D.tests A.D.wallCut N s)^9)
    (N : ℕ) : Nonempty (A.SiteEstimates N (8*n) (JetData.compConst 8 Γ H)) := by
  have hs (x : g.X) : ∃ U : Set (PairLabel g d → ℝ), ∃ hU : IsOpen U,
      ∃ hp : pairPoint g d A.t ∈ U,
      (∀ θ ∈ U, ∀ y, shiftedField A.V₀ θ y ≠ 0 ∧ shiftedField A.V₁ θ y ≠ 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (A.siteTerm N x) (U ×ˢ univ) ∧
      ∀ z (ls : List (Label g d)),
        (A.jets x z (U ×ˢ univ) (hU.prod isOpen_univ) ⟨hp, trivial⟩ ls).DJ
          (g.index x) 8 (A.siteTerm N x) 0
          (JetData.compConst 8 Γ H * (1+‖euclidSite z x‖)^(8*n) * A.wallValue N x z ^ 9) 0 := by
    obtain ⟨O, hO, hbase, hne, hc⟩ := A.centre_open_bounds hloc hjet hac hV₀ hV₁ hframe hτ x
    simp only [hM] at hc
    let v := fun θ => ‖A.centre x (θ,0)‖
    have hv : ContinuousOn v O :=
      ((hc 0 []).smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hθ => ⟨hθ, trivial⟩ : MapsTo (fun θ => (θ, 0)) O (O ×ˢ univ))).norm
    let U := O ∩ v ⁻¹' Iio (1/2)
    have hU : IsOpen U := hv.isOpen_inter_preimage hO isOpen_Iio
    have hp : pairPoint g d A.t ∈ U := ⟨hbase, hsmall x 0⟩
    have hcoord z ls : (A.jets x z (U ×ˢ univ) (hU.prod isOpen_univ) ⟨hp, trivial⟩ ls).Bd
        (g.index x) 8 (A.centre x) 0 M 0 :=
      ⟨(hc z ls).smooth.mono (fun _ h => ⟨h.1.1, trivial⟩), (hc z ls).nonneg, (hc z ls).bound⟩
    exact ⟨U, hU, hp, fun θ hθ => hne θ hθ.1,
      A.site_jets hU hp hcoord (fun θ hθ => hθ.2) hchord hΓ hb hDt hprof N⟩
  choose U hU hp hne hsmooth hbound using hs
  exact ⟨⟨U, hU, hp, hne, hsmooth, hbound⟩⟩

end

end SigmaModel.PenaltyPairMoments.Endpoints
