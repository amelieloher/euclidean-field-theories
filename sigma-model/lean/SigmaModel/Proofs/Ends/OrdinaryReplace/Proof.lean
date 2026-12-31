module

public import SigmaModel.Statements.Ends.Selection
public import SigmaModel.Proofs.Ends.OrdinaryReplace.Search
public import SigmaModel.Proofs.Ends.OrdinaryReplace.Bounds
public import SigmaModel.Proofs.Replace.Spread.Closed.CompactReplacementSpread
public import SigmaModel.Proofs.Replace.Boundary.SingleSite

/-!
# u.cpt.ordinary-replace (P2:L1671–1684): `CompactOrdinaryReplace`

The doubled-chord search ends at a chord `u`. With `u* = ε_T l^(-4/5)`: if `u ≤ u*`
the replacement lemma gives a move with small new chords. Else either the square of
radius `l` at the last centre has large mass (a seed for the filling), or `F_{8/u} < u^α`,
so that the configuration is not stationary and one site can be rotated.

The sparse threshold is the minimum of those of the replacement lemma and of the spread
estimate for the exponent `α` of the former.
-/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.Replace.Compare
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactOrdinaryReplace

/-- The sparse defect bound is monotone in the threshold. -/
theorem sparseDefect_mono {R : ℕ} [NeZero R] {ε ε' rate : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε')
    {K Kbar : Matrix (Site R R) (Site R R) ℝ} (hd : SparseDefect ε rate K Kbar) :
    SparseDefect ε' rate K Kbar := fun x l hl hR =>
  (hd x l hl hR).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε h 2) (Nat.cast_nonneg _))

/-- The quadratic hypotheses are monotone in the sparse threshold. -/
theorem quadratic_mono {R : ℕ} [NeZero R] {P : Problem R} {c C rate ε ε' : ℝ} (hε : 0 ≤ ε)
    (h : ε ≤ ε') (hP : P.Quadratic c C rate ε) : P.Quadratic c C rate ε' :=
  ⟨hP.1, hP.2.1, sparseDefect_mono hε h hP.2.2.1, hP.2.2.2⟩

/-- The square of radius zero is one site. -/
theorem ball_zero {R : ℕ} [NeZero R] (y : Site R R) : ball y 0 = {y} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨centre_mem_ball y 0, fun x hx => ?_⟩
  have h := siteDist_of_mem_ball hx
  exact ((dist_zero_iff y x).mp (by omega)).symm

/-- The choice of `l`: it beats `8/u*` and the filling seed mass, P2:L1677–1681. -/
theorem scale_choice {εT α Mstar l : ℝ} (hε : 0 < εT) (hα8 : α < 1 / 8) (hM : 0 < Mstar)
    (hl : (8 / εT + 1) ^ (5 : ℝ) +
      (2 * Mstar * εT ^ (-(α + 1 / 2)) + 1) ^ (1 / (1 / 10 - 4 * α / 5)) < l) :
    8 / (εT * l ^ (-(4 / 5) : ℝ)) < l ∧
    Mstar * l ^ (-(1 / 2) : ℝ) / √(εT * l ^ (-(4 / 5) : ℝ)) ≤
      (εT * l ^ (-(4 / 5) : ℝ)) ^ α / 2 := by
  set β : ℝ := 1 / 10 - 4 * α / 5 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set a : ℝ := 8 / εT + 1
  set b : ℝ := 2 * Mstar * εT ^ (-(α + 1 / 2)) + 1 with hbdef
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ha5 : 0 ≤ a ^ (5 : ℝ) := Real.rpow_nonneg ha.le _
  have hbβ : 0 ≤ b ^ (1 / β) := Real.rpow_nonneg hb.le _
  have hl0 : 0 < l := by linarith
  have h5 : a ≤ l ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow ha5 (show a ^ (5 : ℝ) ≤ l by linarith)
      (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    rwa [← Real.rpow_mul ha.le, show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb' : b ≤ l ^ β := by
    have h := Real.rpow_le_rpow hbβ (show b ^ (1 / β) ≤ l by linarith) hβ.le
    rwa [← Real.rpow_mul hb.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h
  set us : ℝ := εT * l ^ (-(4 / 5) : ℝ) with husdef
  have hus : 0 < us := mul_pos hε (Real.rpow_pos_of_pos hl0 _)
  constructor
  · rw [div_lt_iff₀ hus]
    have he : l * us = εT * l ^ (1 / 5 : ℝ) := by
      have : l * l ^ (-(4 / 5) : ℝ) = l ^ (1 / 5 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one l]
        rw [← Real.rpow_add hl0]
        norm_num
      rw [husdef, mul_left_comm, this]
    rw [he]
    have h := mul_le_mul_of_nonneg_left h5 hε.le
    have h8 : εT * a = 8 + εT := by
      simp only [a]
      field_simp
    linarith
  · have hsq : 0 < √us := Real.sqrt_pos.mpr hus
    rw [div_le_iff₀ hsq]
    have he : us ^ α / 2 * √us = us ^ (α + 1 / 2) / 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hus]
      ring
    have he' : us ^ (α + 1 / 2) =
        εT ^ (α + 1 / 2) * l ^ β * l ^ (-(1 / 2) : ℝ) := by
      rw [husdef, Real.mul_rpow hε.le (Real.rpow_nonneg hl0.le _), ← Real.rpow_mul hl0.le,
        mul_assoc, ← Real.rpow_add hl0]
      congr 2
      rw [hβdef]
      ring
    rw [he, he']
    have hcancel : εT ^ (α + 1 / 2) * εT ^ (-(α + 1 / 2)) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    have h1 : 2 * Mstar ≤ εT ^ (α + 1 / 2) * l ^ β := by
      have h := mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hε.le (α + 1 / 2))
      have h2 : εT ^ (α + 1 / 2) * b = 2 * Mstar + εT ^ (α + 1 / 2) := by
        rw [hbdef]
        linear_combination (2 * Mstar) * hcancel
      have h3 := Real.rpow_nonneg hε.le (α + 1 / 2)
      linarith
    have h := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl0.le (-(1 / 2) : ℝ))
    linarith

/-- The new chords of a replacement make the first test, P2:L1671–1675. -/
theorem shell_bound {Cw M T εT l ω t : ℝ} (hCw : 0 < Cw) (hM : 0 < M) (hT : 0 < T)
    (hεT : εT ^ p = T / (32 * Cw * M ^ p)) (hε : 0 < εT) (hl : 0 < l) (hω : 0 < ω)
    (hωl : ω⁻¹ ≤ 2 * l) (ht : 0 ≤ t) (htl : t ≤ M * (εT * l ^ (-(4 / 5) : ℝ))) :
    Cw * ω⁻¹ ^ 2 * t ^ p ≤ T / 8 := by
  have hMp : 0 < M ^ p := Real.rpow_pos_of_pos hM _
  have hpow : t ^ p ≤ T / (32 * Cw) * (l ^ 2)⁻¹ := by
    have h := Real.rpow_le_rpow ht htl (show (0 : ℝ) ≤ p by norm_num [p])
    have he : (l ^ (-(4 / 5) : ℝ)) ^ p = (l ^ 2)⁻¹ := by
      rw [← Real.rpow_mul hl.le, show -(4 / 5) * p = -((2 : ℕ) : ℝ) by norm_num [p],
        Real.rpow_neg hl.le, Real.rpow_natCast]
    rw [Real.mul_rpow hM.le (mul_nonneg hε.le (Real.rpow_nonneg hl.le _)),
      Real.mul_rpow hε.le (Real.rpow_nonneg hl.le _), hεT, he] at h
    refine h.trans_eq ?_
    field_simp
  have hω2 : ω⁻¹ ^ 2 ≤ (2 * l) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hω.le) hωl 2
  calc Cw * ω⁻¹ ^ 2 * t ^ p ≤ Cw * (2 * l) ^ 2 * (T / (32 * Cw) * (l ^ 2)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hω2 hCw.le) hpow (Real.rpow_nonneg ht _)
          (mul_nonneg hCw.le (sq_nonneg _))
    _ = T / 8 := by
        field_simp
        ring

end SigmaModel.CompactOrdinaryReplace

namespace SigmaModel

open CompactOrdinaryReplace in
/-- P2:L1671–1684. -/
theorem CompactOrdinaryReplace.proof : CompactOrdinaryReplace.Stmt := by
  intro M hM hrep cstar Cstar csp hcstar hCstar hcsp
  obtain ⟨C₀, r, α, -, -, -, hα, hα4, -, -, -, -, ε₁, -, -, -, hε₁, h1⟩ :=
    hrep cstar Cstar csp hcstar hCstar hcsp
  have hα8 : α < 1 / 8 := by linarith
  obtain ⟨-, -, -, ε₂, -, -, -, hε₂, h2⟩ :=
    CompactReplacementSpread.proof cstar Cstar csp hcstar hCstar hcsp α hα (by linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro Mstar Cw hMstar hCw C cr agr hC hcr hagr
  obtain ⟨τ₁, hτ₁, -, h1⟩ := h1 C cr agr hC hcr hagr
  obtain ⟨τ₂, u₂, hτ₂, hu₂, -, h2⟩ := h2 C cr agr hC hcr hagr
  have hhalf : min τ₁ (min τ₂ (1 / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min τ₁ (min τ₂ (1 / 2)), lt_min hτ₁ (lt_min hτ₂ (by norm_num)),
    by linarith, ?_⟩
  intro ζ τ hζ hζ1 hτ hτ0
  have hτ1 : τ < 1 := by linarith
  have hτ₂' : τ ≤ τ₂ := hτ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨u₁, hu₁, -, h1⟩ := h1 ζ τ hζ hζ1 hτ (hτ0.trans (min_le_left _ _))
  obtain ⟨u₃, δ₃, hu₃, hδ₃, h3⟩ :=
    CompactReplaceSingleSite.proof M hM C cr agr hC hcr hagr ζ τ hζ hζ1 hτ hτ1
  have hM0 : 0 < M := by linarith
  -- the threshold on the chords
  set w : ℝ := min (τ / (32 * M)) (min u₁ (min u₂ u₃)) with hwdef
  have hw : 0 < w := lt_min (by positivity) (lt_min hu₁ (lt_min hu₂ hu₃))
  have hwτ : w ≤ τ / (32 * M) := min_le_left _ _
  have hw₁ : w ≤ u₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hw₂ : w ≤ u₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw₃ : w ≤ u₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMw : M * w ≤ τ / 32 := by
    have h := mul_le_mul_of_nonneg_left hwτ hM0.le
    refine h.trans_eq ?_
    field_simp
  have hwsmall : w ≤ τ / 320 := by
    have h := mul_le_mul_of_nonneg_right hM.le hw.le
    linarith
  have hp0 : p ≠ 0 := by norm_num [p]
  have hroot : (8 * (w ^ p / 8)) ^ (1 / p) = w := by
    rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0), one_div, Real.rpow_rpow_inv hw.le hp0]
  refine ⟨w ^ p / 8, div_pos (Real.rpow_pos_of_pos hw _) (by norm_num), ?_, ?_⟩
  · rw [hroot]
    linarith
  intro T hT hTw
  have hB : (8 * T) ^ (1 / p) ≤ w := by
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [p])
  -- the threshold on the rate
  set εT : ℝ := (T / (32 * Cw * M ^ p)) ^ (1 / p) with hεTdef
  have hMp : 0 < M ^ p := Real.rpow_pos_of_pos hM0 _
  have hbase : 0 < T / (32 * Cw * M ^ p) := by positivity
  have hεT : 0 < εT := Real.rpow_pos_of_pos hbase _
  have hεTp : εT ^ p = T / (32 * Cw * M ^ p) := by
    rw [hεTdef, one_div, Real.rpow_inv_rpow hbase.le hp0]
  set L : ℝ := (8 / εT + 1) ^ (5 : ℝ) +
    (2 * Mstar * εT ^ (-(α + 1 / 2)) + 1) ^ (1 / (1 / 10 - 4 * α / 5)) with hLdef
  have hL : 0 ≤ L := add_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _)
  refine ⟨min (1 / 4) (1 / (L + 1)), lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro ω hω hωle
  dsimp only
  set l : ℕ := ⌊1 / ω⌋₊ with hldef
  have hlfloor : 1 / ω < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLω : L + 1 ≤ 1 / ω := by
    rw [le_div_iff₀ hω]
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < L + 1)).mp (hωle.trans (min_le_right _ _))
    linarith
  have hLl : L < (l : ℝ) := by linarith
  have hl4 : 4 ≤ l := by
    apply Nat.le_floor
    rw [le_div_iff₀ hω]
    have h := hωle.trans (min_le_left _ _)
    push_cast
    linarith
  have hl1 : 1 ≤ l := by omega
  have hlR : (4 : ℝ) ≤ l := by exact_mod_cast hl4
  have hl0 : (0 : ℝ) < l := by linarith
  have hωl : ω⁻¹ ≤ 2 * (l : ℝ) := by
    rw [← one_div]
    linarith
  obtain ⟨h8l, hmassl⟩ := scale_choice hεT hα8 hMstar (l := (l : ℝ)) (by rwa [← hLdef])
  set us : ℝ := εT * (l : ℝ) ^ (-(4 / 5) : ℝ) with husdef
  have hus : 0 < us := mul_pos hεT (Real.rpow_pos_of_pos hl0 _)
  -- the threshold on δ
  intro A hA D
  obtain ⟨δ₁, hδ₁, h1⟩ := h1 A hA D
  set X : ℝ := us ^ α * ζ * √us / (72 * (l : ℝ) ^ 2) with hXdef
  have hX : 0 < X := by
    have h1 : 0 < us ^ α := Real.rpow_pos_of_pos hus _
    have h2 : 0 < √us := Real.sqrt_pos.mpr hus
    positivity
  refine ⟨min (min δ₁ δ₃) (min (min 1 (X ^ 4)) (T / 320)),
    lt_min (lt_min hδ₁ hδ₃) (lt_min (lt_min one_pos (pow_pos hX 4)) (by positivity)),
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  intro δ hδ hδle
  have hδ₁' : δ ≤ δ₁ := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₃' : δ ≤ δ₃ := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 :=
    hδle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδX : δ ≤ X ^ 4 :=
    hδle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδT : δ ≤ T / 320 := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set k : ℕ := ⌈200 * δ ^ (-5 / 4 : ℝ)⌉₊ + ⌈12 / δ⌉₊ + ⌈4 * δ ^ (-5 / 4 : ℝ)⌉₊ + 1 with hkdef
  refine ⟨k, by omega, ?_⟩
  intro R _ hR P hd hPζ hPτ hPT hPω hPδ hquad hreg hside hs hEcut hδu
  have hchord : ∀ e, chord P.q e ≤ (8 * T) ^ (1 / p) := fun e => by
    refine chord_le_of_weighted hT ?_ e (rate := ω)
    exact hEcut
  have hu0 : 0 < P.u := hδ.trans_le hδu
  obtain ⟨x', f, hf, huf, hdist, hloc⟩ := search hchord (y := P.x) (f := P.central) P.end_mem hu0
  set u : ℝ := chord P.q f with hudef
  have hδu' : δ ≤ u := hδu.trans huf
  have hu : 0 < u := hδ.trans_le hδu'
  have huw : u ≤ w := (hchord f).trans hB
  have htravel : (siteDist P.x x' : ℝ) ≤ 200 * δ ^ (-5 / 4 : ℝ) :=
    hdist.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ hδu (by norm_num)) (by norm_num))
  have htravelN : siteDist P.x x' ≤ ⌈200 * δ ^ (-5 / 4 : ℝ)⌉₊ := by
    exact_mod_cast htravel.trans (Nat.le_ceil _)
  have hx' : x' ∈ ball P.x k := mem_ball_of_siteDist (by omega)
  let P' : Problem R := ⟨P.d, P.U, P.K, P.Kbar, P.s₀, P.q, x', f, hf⟩
  have hlocal : P'.Local := by
    refine ⟨hd, fun e => ?_, ?_, ?_, hloc⟩
    · change chord P.q e < P.d.τ / 8
      rw [hPτ]
      linarith [(hchord e).trans hB]
    · change P.d.δ ≤ u
      rw [hPδ]
      exact hδu'
    · change (2000 : ℝ) * (P.d.δ ^ (-5 / 4 : ℝ) + P.s₀ + 1) ≤ R
      rw [hPδ]
      exact hside
  have hreg' : P'.Regular C cr agr := hreg
  have hqchord : ∀ e, chord P.q e ≤ P.d.τ / 16 := fun e => by
    rw [hPτ]
    linarith [(hchord e).trans hB]
  have hnew : ∀ t : ℝ, t ≤ M * u → t ≤ P.d.τ / 16 := fun t ht => by
    rw [hPτ]
    linarith [ht.trans (mul_le_mul_of_nonneg_left huw hM0.le)]
  by_cases hsmall : u ≤ us
  · right
    have himp : P'.Improves M :=
      h1 R P' (quadratic_mono (le_min hε₁.le hε₂.le) (min_le_left _ _) hquad) hreg' hlocal
        hPζ hPτ (huw.trans hw₁) (hPδ.trans_le hδ₁') (by
          change (P.s₀ : ℝ) ≤ A * (1 + |Real.log P.d.δ|) ^ D
          rwa [hPδ])
    obtain ⟨q', hfix, -, hdrop, hch⟩ := himp
    change ∀ y ∉ ball x' (radius (4 * u ^ (-5 / 4 : ℝ))), q' y = P.q y at hfix
    change ∀ e ∈ touchingBonds (ball x' (radius (4 * u ^ (-5 / 4 : ℝ)))),
      chord q' e ≤ M * u at hch
    have hr : radius (4 * u ^ (-5 / 4 : ℝ)) ≤ k := by
      have h1 : radius (4 * u ^ (-5 / 4 : ℝ)) ≤ ⌈4 * δ ^ (-5 / 4 : ℝ)⌉₊ := by
        refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hδ hδu' (by norm_num)) (by norm_num)
      omega
    refine ⟨x', hx', _, hr, q', ⟨hfix, fun e he => ⟨hqchord e, hnew _ (hch e he)⟩, hdrop⟩,
      Or.inl fun e he => ?_⟩
    rw [hPω]
    exact shell_bound hCw hM0 hT hεTp hεT hl0 hω hωl (norm_nonneg _)
      ((hch e he).trans (mul_le_mul_of_nonneg_left hsmall hM0.le))
  · have husu : us < u := lt_of_not_ge hsmall
    by_cases hmass : Mstar * (l : ℝ) ^ (2 - p) ≤ squarePower P.q x' l
    · exact Or.inl ⟨x', hx', hmass⟩
    right
    have h8u : 8 / u < (l : ℝ) :=
      (div_le_div_of_nonneg_left (by norm_num) hus husu.le).trans_lt h8l
    have hrad : radius (8 / u) ≤ l := by
      have h := Nat.floor_le_floor h8u.le
      rwa [Nat.floor_natCast] at h
    have hlam : lambda P.d = ζ * δ ^ (-1 / 4 : ℝ) := by
      unfold lambda
      rw [hPζ, hPδ]
    have hlam0 : 0 < lambda P.d := by
      rw [hlam]
      exact mul_pos hζ (Real.rpow_pos_of_pos hδ _)
    have hq1 : ∀ e, chord P.q e ≤ 1 := fun e => by linarith [(hchord e).trans hB]
    have hF : P'.F (8 / P'.u) ≤ P'.u ^ α := by
      change Replace.F (lambda P.d) u (Replace.ambient P.q) x' (8 / u) ≤ u ^ α
      refine (F_le hlam0 hu P.q x' hl1 hrad hq1).trans ?_
      have hsq : 0 < √us := Real.sqrt_pos.mpr hus
      have hsqle : √us ≤ √u := Real.sqrt_le_sqrt husu.le
      -- the squared chords
      have hfirst : 18 * (l : ℝ) ^ 2 / (lambda P.d * √u) ≤ us ^ α / 4 := by
        have hquarter : δ ^ (1 / 4 : ℝ) ≤ X := by
          have h := Real.rpow_le_rpow hδ.le hδX (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rwa [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast hX.le four_ne_zero,
            show ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 by norm_num] at h
        have hinv : δ ^ (-1 / 4 : ℝ) = (δ ^ (1 / 4 : ℝ))⁻¹ := by
          rw [← Real.rpow_neg hδ.le]
          norm_num
        have hd4 : 0 < δ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hδ _
        have h72 : 72 * (l : ℝ) ^ 2 * δ ^ (1 / 4 : ℝ) ≤ us ^ α * ζ * √us := by
          have h := mul_le_mul_of_nonneg_left hquarter
            (show (0 : ℝ) ≤ 72 * (l : ℝ) ^ 2 by positivity)
          refine h.trans_eq ?_
          rw [hXdef]
          field_simp
        rw [div_le_iff₀ (mul_pos hlam0 (hsq.trans_le hsqle)), hlam, hinv]
        have h : 72 * (l : ℝ) ^ 2 * δ ^ (1 / 4 : ℝ) ≤ us ^ α * ζ * √u :=
          h72.trans (mul_le_mul_of_nonneg_left hsqle
            (mul_nonneg (Real.rpow_nonneg hus.le _) hζ.le))
        rw [show us ^ α / 4 * (ζ * (δ ^ (1 / 4 : ℝ))⁻¹ * √u) =
          (us ^ α * ζ * √u) / (4 * δ ^ (1 / 4 : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      -- the powers
      have hsecond : squarePower P.q x' l / √u ≤ us ^ α / 2 := by
        have hlt : squarePower P.q x' l ≤ Mstar * (l : ℝ) ^ (-(1 / 2) : ℝ) := by
          have h := (lt_of_not_ge hmass).le
          rwa [show (2 : ℝ) - p = -(1 / 2) by norm_num [p]] at h
        refine le_trans ?_ hmassl
        exact div_le_div₀ (mul_nonneg hMstar.le (Real.rpow_nonneg hl0.le _)) hlt hsq hsqle
      have hmono : us ^ α ≤ u ^ α := Real.rpow_le_rpow hus.le husu.le hα.le
      have h0 : 0 ≤ us ^ α := Real.rpow_nonneg hus.le _
      linarith
    have hns : ¬ P'.Stationary := fun hstat =>
      not_lt_of_ge hF (h2 R P' (quadratic_mono (le_min hε₁.le hε₂.le) (min_le_right _ _) hquad)
        hreg' hlocal (hPτ.trans_le hτ₂') (huw.trans hw₂) hstat)
    obtain ⟨y, hy, q', hfix, -, hdrop, hclose, hch, -⟩ :=
      h3 R P' hreg' hlocal hPζ hPτ (huw.trans hw₃) (hPδ.trans_le hδ₃') hns
    change y ∈ ball x' (radius (6 / u)) at hy
    change ∀ z ≠ y, q' z = P.q z at hfix
    change ‖(q' y : Amb 3) - P.q y‖ ≤ P.d.δ ^ 10 at hclose
    change ∀ e ∈ touchingBonds ({y} : Finset (Site R R)), chord q' e ≤ M * u at hch
    have hyk : y ∈ ball P.x k := by
      have h1 : (siteDist x' y : ℝ) ≤ 12 / δ := by
        have h2 : (siteDist x' y : ℝ) ≤ 2 * (radius (6 / u) : ℝ) := by
          exact_mod_cast siteDist_of_mem_ball hy
        have h3 : (radius (6 / u) : ℝ) ≤ 6 / u := Nat.floor_le (by positivity)
        have h4 : 6 / u ≤ 6 / δ := div_le_div_of_nonneg_left (by norm_num) hδ hδu'
        have h5 : 12 / δ = 2 * (6 / δ) := by ring
        linarith
      have h1N : siteDist x' y ≤ ⌈12 / δ⌉₊ := by exact_mod_cast h1.trans (Nat.le_ceil _)
      exact mem_ball_of_siteDist (by have := dist_triangle P.x x' y; omega)
    refine ⟨y, hyk, 0, Nat.zero_le _, q', ?_, Or.inr ?_⟩
    · rw [ReplacementCandidate, ball_zero]
      exact ⟨fun z hz => hfix z (by simpa using hz),
        fun e he => ⟨hqchord e, hnew _ (hch e he)⟩, hdrop⟩
    · rw [ball_zero]
      refine (variation_single hfix hclose fun e he =>
        ⟨hq1 e, (hnew _ (hch e he)).trans (by linarith)⟩).trans ?_
      have h10 : δ ^ 10 ≤ δ := pow_le_of_le_one hδ.le hδ1 (by norm_num)
      rw [hPδ]
      linarith

end SigmaModel
