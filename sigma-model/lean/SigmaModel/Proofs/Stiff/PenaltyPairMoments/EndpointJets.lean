module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Readouts

/-! # PenaltyPairMoments: uniform endpoint jets and their difference, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments.Endpoints

open Compact Stiff ConditionalTaylor Set Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ} (A : Endpoints g d)

theorem spin_size_ambient {j : ℕ} {K ac : ℝ}
    (hloc : g.LocalCentres A.D.tests.τ j A.D.centres)
    (hjet : g.CentreJetBound (4*A.D.tests.τ) K ac A.D.centres 8) (hac : 0 < ac)
    (V : Config g.Y (d+1)) (hV : V ∈ chart (4*A.D.tests.τ)) (x : g.X)
    (m : ℕ) (hm : m ≤ 8) (y : Fin m → g.Y) (k : Fin m → Fin (d+1)) :
    ‖iteratedFDeriv ℝ m (normalizedExtension (fun W => (A.D.centres W x : Amb (d+1))))
      (coarseBase V) (fun i => Pi.single (y i) (EuclideanSpace.single (k i) 1))‖ ≤
      (max 1 |K| * Real.exp (A.r * (16*j))) *
        Real.exp (-A.r * ∑ i, (siteDist (g.index x) (y i) : ℝ)) := by
  let M := max 1 |K|
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  by_cases hnear : ∀ i, y i ∈ ball (g.index x) j
  · have hsum : ∑ i, (siteDist (g.index x) (y i) : ℝ) ≤ 16*(j : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin m, (2*j : ℝ) := Finset.sum_le_sum fun i _ => by
          exact_mod_cast ball_siteDist_le (hnear i)
        _ = (m : ℝ) * (2*j) := by simp
        _ ≤ 16*j := by
          have hh : (m : ℝ) ≤ 8 := by exact_mod_cast hm
          nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) j)]
    refine le_trans (b := M) ?_ ?_
    · rcases Nat.eq_zero_or_pos m with rfl | hm₀
      · rw [iteratedFDeriv_zero_apply]
        unfold coarseBase
        rw [CompactLocalCentres.normalizedExtension_coe, norm_spin]
        exact le_max_left _ _
      · have h := hjet V hV x m hm₀ hm y (fun i => EuclideanSpace.single (k i) 1)
          (fun i => by simp)
        exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)).trans
          (le_trans (mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hac.le)
              (Nat.cast_nonneg _)))) (le_max_right _ _)))
    · rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hM (Real.one_le_exp (by
        nlinarith [mul_nonneg A.rate_pos.le (sub_nonneg.mpr hsum)]))
  · obtain ⟨i, hi⟩ := not_forall.mp hnear
    have h := ConditionalWallDerivatives.iteratedFDeriv_far hloc x V hV (y i) hi
      (fun l => Pi.single (y l) (EuclideanSpace.single (k l) (1 : ℝ))) i _ rfl
    unfold coarseBase
    rw [h, norm_zero]
    positivity

theorem spin_bound {j : ℕ} {K ac : ℝ}
    (hloc : g.LocalCentres A.D.tests.τ j A.D.centres)
    (hjet : g.CentreJetBound (4*A.D.tests.τ) K ac A.D.centres 8) (hac : 0 < ac)
    (hV₀ : A.V₀ ∈ chart (4*A.D.tests.τ)) (hV₁ : A.V₁ ∈ chart (4*A.D.tests.τ))
    {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)} {hU : IsOpen U}
    {hp : A.base z ∈ U} {ls : List (Label g d)}
    (hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (A.spin A.V₀ x) U)
    (hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (A.spin A.V₁ x) U) :
    let Q := A.jets x z U hU hp ls
    let C := max 1 |K| * Real.exp (A.r * (16*j))
    Q.Bd (g.index x) 8 (A.spin A.V₀ x) 0 C 0 ∧
    Q.Bd (g.index x) 8 (A.spin A.V₁ x) 0 C 0 ∧
    Q.Bd (g.index x) 8 (fun p => A.scale x • (A.spin A.V₁ x p - A.spin A.V₀ x p))
      0 (2 * Real.exp (A.r * (2*j)) * C) 0 := by
  let C := max 1 |K| * Real.exp (A.r * (16*j))
  let Q := A.jets x z U hU hp ls
  have hC : 0 ≤ C := by positivity
  have hd (V : Config g.Y (d+1)) (hV : V ∈ chart (4*A.D.tests.τ)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun W => (A.D.centres W x : Amb (d+1))))
        (coarseBase V) :=
    (hloc.2.2 x).contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart _)).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ _ hV))
  have h₀ : Q.Bd (g.index x) 8 (A.spin A.V₀ x) 0 C 0 := by
    have hh := A.bound_pull_pair (x := x) (ls := ls) (hU := hU) (hp := hp) 1 0
      (hd _ hV₀) (hd _ hV₁) hC (by simpa only [spin, one_smul, zero_smul, add_zero] using hs₀)
      (fun m hm y k => by
        simpa only [one_smul, zero_smul, add_zero] using
          A.spin_size_ambient hloc hjet hac _ hV₀ x m hm y k)
    simpa only [spin, one_smul, zero_smul, add_zero] using hh
  have h₁ : Q.Bd (g.index x) 8 (A.spin A.V₁ x) 0 C 0 := by
    have hh := A.bound_pull_pair (x := x) (ls := ls) (hU := hU) (hp := hp) 0 1
      (hd _ hV₀) (hd _ hV₁) hC (by simpa only [spin, one_smul, zero_smul, zero_add] using hs₁)
      (fun m hm y k => by
        simpa only [one_smul, zero_smul, zero_add] using
          A.spin_size_ambient hloc hjet hac _ hV₁ x m hm y k)
    simpa only [spin, one_smul, zero_smul, zero_add] using hh
  refine ⟨h₀, h₁, ?_⟩
  have h := (h₁.sub h₀).const_smul (A.scale x)
  by_cases hr : A.dist x ≤ (2*j : ℝ)
  · refine h.mono le_rfl le_rfl ?_
    rw [abs_of_pos (A.scale_pos x), scale]
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr A.rate_pos.le)
    calc
      _ ≤ Real.exp (A.r * (2*j)) * (C + C) := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := by ring
  · have he : (fun p => A.scale x • (A.spin A.V₁ x p - A.spin A.V₀ x p)) =ᶠ[𝓝 (A.base z)]
        fun _ => 0 := by
      filter_upwards [A.spin_agree_near hloc (lt_of_not_ge hr) z] with p hp'
      rw [hp', sub_self, smul_zero]
    refine ⟨h.smooth, by positivity, fun m hm J => ?_⟩
    rw [A.env_eq]
    unfold JetData.jet
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply, norm_zero]
    positivity

/-- Frame jets at the endpoints in their own moving gauges. -/
structure FrameBounds (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  value : ∀ x, 0 < A.dist x → ∀ u : Amb d,
    ‖A.E₁ x u - A.E₀ x u‖ ≤ C * A.D.tests.τ * Real.exp (-A.r * A.dist x) * ‖u‖
  jets : ∀ x m, 1 ≤ m → m ≤ 8 → ∀ (y : Fin m → g.Y) (u : Fin m → Amb (d+1)),
    (∀ i, ‖u i‖ ≤ 1) → ∀ e : Amb d, ‖e‖ ≤ 1 →
    let near := ∑ i, (siteDist (g.index x) (y i) : ℝ)
    ‖jet (fun W => A.D.localFrame A.V₁ A.E₁ W x e) A.V₁ y u‖ ≤ C * Real.exp (-A.r * near) ∧
    ‖jet (fun W => A.D.localFrame A.V₁ A.E₁ W x e) A.V₁ y u -
      jet (fun W => A.D.localFrame A.V₀ A.E₀ W x e) A.V₀ y u‖ ≤
      C * Real.exp (-A.r * (A.dist x + near))


theorem frame_size_ambient {C : ℝ} (h : A.FrameBounds C) (hτ : A.D.tests.τ ≤ 1)
    (x : g.X) (e : Amb d) (he : ‖e‖ ≤ 1)
    (m : ℕ) (hm : m ≤ 8) (y : Fin m → g.Y) (k : Fin m → Fin (d+1)) :
    let f₀ := fun W => A.D.localFrame A.V₀ A.E₀ W x e
    let f₁ := fun W => A.D.localFrame A.V₁ A.E₁ W x e
    let K := 2*(1+C) * Real.exp (-A.r * ∑ i, (siteDist (g.index x) (y i) : ℝ))
    let u := fun i => EuclideanSpace.single (k i) (1 : ℝ)
    ‖jet f₀ A.V₀ y u‖ ≤ K ∧ ‖jet f₁ A.V₁ y u‖ ≤ K ∧
      ‖A.scale x • (jet f₁ A.V₁ y u - jet f₀ A.V₀ y u)‖ ≤ K := by
  dsimp only
  have hC := h.nonneg
  rcases Nat.eq_zero_or_pos m with rfl | hm₀
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    have hg (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (A.D.pred V) E) :
        jet (fun W => A.D.localFrame V E W x e) V y
          (fun i => EuclideanSpace.single (k i) (1 : ℝ)) = E x e := by
      unfold jet
      rw [iteratedFDeriv_zero_apply, CompactLocalCentres.normalizedExtension_coe]
      exact ConditionalFrameTransport.transport_self ((hE x).2.2 e)
    rw [hg _ _ A.frame₀, hg _ _ A.frame₁]
    have hn (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (A.D.pred V) E) :
        ‖E x e‖ = ‖e‖ := by
      obtain ⟨L, hL⟩ := (hE x).2.1
      rw [hL, LinearIsometry.norm_map]
    refine ⟨(hn _ _ A.frame₀).trans_le (he.trans (by linarith)),
      (hn _ _ A.frame₁).trans_le (he.trans (by linarith)), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (A.scale_pos x).le]
    rcases eq_or_lt_of_le (changedDist_nonneg A.V₀ A.V₁ (g.index x)) with hr | hr
    · have hh : A.dist x = 0 := hr.symm
      rw [scale, hh, mul_zero, Real.exp_zero, one_mul]
      exact (norm_sub_le _ _).trans (by rw [hn _ _ A.frame₀, hn _ _ A.frame₁]; linarith)
    · have hh := h.value x hr e
      calc
        _ ≤ A.scale x * (C * A.D.tests.τ * Real.exp (-A.r * A.dist x) * ‖e‖) :=
          mul_le_mul_of_nonneg_left hh (A.scale_pos x).le
        _ = C * A.D.tests.τ * ‖e‖ := by
          rw [scale, show (-A.r * A.dist x) = -(A.r * A.dist x) by ring, Real.exp_neg]
          field_simp
        _ ≤ 2*(1+C) := by
          calc
            _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hτ hC) he
              (norm_nonneg _) (by positivity)
            _ ≤ _ := by linarith
  · let s := ∑ i, (siteDist (g.index x) (y i) : ℝ)
    obtain ⟨h₁, hδ⟩ := h.jets x m hm₀ hm y
      (fun i => EuclideanSpace.single (k i) 1) (fun i => by simp) e he
    change _ ≤ C * Real.exp (-A.r*s) at h₁
    change _ ≤ C * Real.exp (-A.r*(A.dist x+s)) at hδ
    have hdiff : ‖A.scale x •
        (jet (fun W => A.D.localFrame A.V₁ A.E₁ W x e) A.V₁ y
          (fun i => EuclideanSpace.single (k i) (1 : ℝ)) -
        jet (fun W => A.D.localFrame A.V₀ A.E₀ W x e) A.V₀ y
          (fun i => EuclideanSpace.single (k i) (1 : ℝ)))‖ ≤ C * Real.exp (-A.r*s) := by
      rw [norm_smul, Real.norm_of_nonneg (A.scale_pos x).le]
      refine (mul_le_mul_of_nonneg_left hδ (A.scale_pos x).le).trans_eq ?_
      rw [scale, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hdist : 0 ≤ A.dist x := changedDist_nonneg _ _ _
    have h_exp : Real.exp (-A.r*(A.dist x+s)) ≤ Real.exp (-A.r*s) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg A.rate_pos.le hdist])
    have hδ' := hδ.trans (mul_le_mul_of_nonneg_left h_exp hC)
    refine ⟨?_, h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
      hdiff.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))⟩
    have hh (a b : Amb (d+1)) : ‖a‖ ≤ ‖b‖ + ‖b-a‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le b (b-a)
    exact (hh _ _).trans ((add_le_add h₁ hδ').trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

theorem frame_bound {C : ℝ} (h : A.FrameBounds C) (hτ : A.D.tests.τ ≤ 1)
    {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)} {hU : IsOpen U}
    {hp : A.base z ∈ U} {ls : List (Label g d)} (e : Amb d) (he : ‖e‖ ≤ 1)
    (hf₀ : ContDiffAt ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun W => A.D.localFrame A.V₀ A.E₀ W x e)) (coarseBase A.V₀))
    (hf₁ : ContDiffAt ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun W => A.D.localFrame A.V₁ A.E₁ W x e)) (coarseBase A.V₁))
    (hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (A.frame A.V₀ A.E₀ x e) U)
    (hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (A.frame A.V₁ A.E₁ x e) U) :
    let Q := A.jets x z U hU hp ls
    let B := 2*(1+C)
    Q.Bd (g.index x) 8 (A.frame A.V₀ A.E₀ x e) 0 B 0 ∧
    Q.Bd (g.index x) 8 (A.frame A.V₁ A.E₁ x e) 0 B 0 ∧
    Q.Bd (g.index x) 8
      (fun p => A.scale x • (A.frame A.V₁ A.E₁ x e p - A.frame A.V₀ A.E₀ x e p)) 0 B 0 := by
  have hC := h.nonneg
  have hB : 0 ≤ 2*(1+C) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hh := A.bound_pull_pair (x := x) (ls := ls) (hU := hU) (hp := hp) 1 0 hf₀ hf₁ hB
      (by simpa only [frame, one_smul, zero_smul, add_zero] using hs₀)
      (fun m hm y k => by
        unfold coarseBase
        simpa only [one_smul, zero_smul, add_zero, jet] using
          (A.frame_size_ambient h hτ x e he m hm y k).1)
    simpa only [frame, one_smul, zero_smul, add_zero] using hh
  · have hh := A.bound_pull_pair (x := x) (ls := ls) (hU := hU) (hp := hp) 0 1 hf₀ hf₁ hB
      (by simpa only [frame, one_smul, zero_smul, zero_add] using hs₁)
      (fun m hm y k => by
        unfold coarseBase
        simpa only [one_smul, zero_smul, zero_add, jet] using
          (A.frame_size_ambient h hτ x e he m hm y k).2.1)
    simpa only [frame, one_smul, zero_smul, zero_add] using hh
  · have hh := A.bound_pull_pair (x := x) (ls := ls) (hU := hU) (hp := hp)
      (-A.scale x) (A.scale x) hf₀ hf₁ hB
      (by
        exact (hs₀.const_smul (-A.scale x)).add (hs₁.const_smul (A.scale x)))
      (fun m hm y k => by
        unfold coarseBase
        dsimp only
        rw [neg_smul, neg_add_eq_sub, ← smul_sub]
        exact (A.frame_size_ambient h hτ x e he m hm y k).2.2)
    have heq : (fun p => A.scale x • (A.frame A.V₁ A.E₁ x e p - A.frame A.V₀ A.E₀ x e p)) =
        (fun p => (-A.scale x) • A.frame A.V₀ A.E₀ x e p +
          A.scale x • A.frame A.V₁ A.E₁ x e p) := by
      funext p
      rw [smul_sub, neg_smul, neg_add_eq_sub]
    rw [heq]
    exact hh

end

end SigmaModel.PenaltyPairMoments.Endpoints
