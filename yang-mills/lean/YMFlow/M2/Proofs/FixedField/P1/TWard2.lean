module

public import YMFlow.M2.Proofs.FixedField.P1.TWard
public import YMFlow.M2.Proofs.FixedField.S1.Unique
public import YMFlow.M2.Proofs.FixedField.S1.RadiusEx
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Laplace.RQ17
public import YMFlow.Lib.Critical.XM3

/-!
# l.fixedfield (i), helper: the torus Ward identity for a critical family at fixed radii

`torus_ward_fam`: the Ward identity `D²(t ∘ exp)(0)[A, ∇φ] = 0` for a critical family at fixed radii
`(r₀, r'₀)` (the radius of `TorOK` is chosen per torus below `r₀`; the families agree near `V = 1`).
`torus_lam_zero`: the same, written for the cell-`0` colour trace of `log 𝒞` and the gradient of a point
mass, in the form compared with `ℤ⁴` by x.critcoeff `Compare`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2 YMFlow.Lib.SUChart

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- **The torus Ward identity for a critical family at fixed radii.** -/
theorem torus_ward_fam (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ : ℝ}
    (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀) (hr₀8 : 8 * r₀ ≤ K.δ₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {Ustar₀ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r'₀) → IsCriticalT K (W 0) r₀ V (Ustar₀ V))
    {S : Type} [Fintype S] (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N)
    (hC2 : ContDiffAt ℝ 2 (fun B => tTor K (W 0) Ustar₀ l₀ (expField B)) 0)
    (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) :
    fderiv ℝ (fderiv ℝ (fun B => tTor K (W 0) Ustar₀ l₀ (expField B))) 0 A (grad φ) = 0 := by
  obtain ⟨δ, C, hR⟩ := S1.exists_rad K W Lc H
  have hδ := hR.δ_pos
  have hC := hR.one_le_C
  have hC3 : 0 < 3 * C := by linarith
  set r := min r₀ (δ / (3 * C)) with hrdef
  have hr : 0 < r := lt_min hr₀ (div_pos hδ hC3)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrδ : 3 * C * r ≤ δ := by
    have : r ≤ δ / (3 * C) := min_le_right _ _
    rw [le_div_iff₀ hC3] at this; linarith
  have hr8 : 8 * r ≤ K.δ₀ := by linarith
  obtain ⟨s, hs, hBs⟩ := hcrit r hr hrr₀
  have hr' : 0 < min s r'₀ := lt_min hs hr'₀
  have hBr := hBs _ hr' (min_le_left _ _)
  obtain ⟨cH, hcH, hT⟩ := S1.critT_of_body hr' hBr
  obtain ⟨Ustar, hU⟩ := hT Lc
  have hok : TorOK K W Lc Ustar H δ C r (min s r'₀) cH := ⟨hN, hR, hU, hBr, hrδ, hr, hr8, hcH⟩
  have hm0 : 0 < min (min s r'₀) r'₀ := lt_min hr' hr'₀
  have hev : (fun B => tTor K (W 0) Ustar l₀ (expField B)) =ᶠ[𝓝 0]
      fun B => tTor K (W 0) Ustar₀ l₀ (expField B) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Field (Torus Lc) (Lie N)) hm0] with B hB
    have hV : ∀ f, absSU (expField B f) ≤ min (min s r'₀) r'₀ := fun f => by
      refine (absSU_expSU_le hN (B f)).trans ?_
      rw [Metric.mem_ball, dist_zero_right] at hB
      exact (norm_le_pi_norm B f).trans hB.le
    simp only [tTor]
    rw [S1.ustar_eq_of_body hB₀ hU hrr₀ hT₀ _ hV]
  have hw := hok.ward l₀ hr' (hC2.congr_of_eventuallyEq hev) φ A
  rwa [hev.fderiv.fderiv_eq] at hw

/-- `∇` of a point mass on a torus. -/
theorem grad_single {L : ℕ+} (z : Pt (Torus L)) (Z : Lie N) :
    grad (Pi.single z Z : Pt (Torus L) → Lie N) =
      ∑ i : Dir, (atLink ((z - unit i, i) : Link (Torus L)) Z - atLink ((z, i) : Link (Torus L)) Z) := by
  funext e
  obtain ⟨w, j⟩ := e
  simp only [grad, Link.tgt, Finset.sum_apply, Pi.sub_apply, atLink, Pi.single_apply, Prod.mk.injEq,
    Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp),
    Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
  simp [eq_sub_iff_add_eq]

theorem projLink_mk (L : ℕ+) (x : Pt ℤ) (i : Dir) : projLink L ((x, i) : Link ℤ) = (proj L x, i) := rfl

/-- `D²(Σ F_a) = Σ D²F_a` for `C²` summands. -/
theorem fderiv2_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} (s : Finset ι)
    {F : ι → E → ℝ} {x : E} (hF : ∀ a ∈ s, ContDiffAt ℝ 2 (F a) x) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ a ∈ s, F a y)) x = ∑ a ∈ s, fderiv ℝ (fderiv ℝ (F a)) x := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ a ∈ s, DifferentiableAt ℝ (F a) y :=
    (Filter.eventually_all_finset s).2 fun a ha =>
      ((hF a ha).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => ∑ a ∈ s, F a y) =ᶠ[𝓝 x] fun y => ∑ a ∈ s, fderiv ℝ (F a) y := by
    filter_upwards [hev] with y hy
    exact fderiv_fun_sum hy
  rw [h1.fderiv_eq]
  exact fderiv_fun_sum fun a ha =>
    ((hF a ha).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-! ### The free links of the coarse cell `0` on the torus -/

theorem not_inTreeT_sT (K : Construction N ε) (Lc : ℕ+) (a : FreeIdx K.b N) :
    ¬ inTreeT K.b (projLink (K.fineSide Lc) (a.1.link 0)) := by
  rw [YMFlow.Lib.Graphs.inTreeT_projLink_iff ⟨Lc, rfl⟩]
  exact a.2

/-- The torus free link of `(0, a)`. -/
def sT (K : Construction N ε) (Lc : ℕ+) (a : FreeIdx K.b N) : FreeLinkT K.b (K.fineSide Lc) N :=
  ⟨(projLink (K.fineSide Lc) (a.1.link 0), a.1.2.2), not_inTreeT_sT K Lc a⟩

/-- The same cell index with the colour `α`. -/
def recol {b : ℕ} (a : FreeIdx b N) (α : LieIdx N) : FreeIdx b N := ⟨(a.1.1, a.1.2.1, α), a.2⟩

/-- `(i, α) ↦ i` with colour `α`, for the indices of colour `α₀`. -/
def colEquiv {b : ℕ} (α₀ : LieIdx N) : {a : FreeIdx b N // a.1.2.2 = α₀} × LieIdx N ≃ FreeIdx b N where
  toFun p := recol p.1.1 p.2
  invFun a := (⟨recol a α₀, rfl⟩, a.1.2.2)
  left_inv p := by
    obtain ⟨⟨i, hi⟩, α⟩ := p
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl
    simp only [recol]
    rw [← hi]
  right_inv a := rfl

theorem cellTr_sT (α₀ : LieIdx N)
    (L : Matrix (FreeLinkT K.b (K.fineSide Lc) N) (FreeLinkT K.b (K.fineSide Lc) N) ℝ) :
    cellTr (fun i : {a : FreeIdx K.b N // a.1.2.2 = α₀} => sT K Lc i.1) L =
      ∑ a : FreeIdx K.b N, L (sT K Lc a) (sT K Lc a) := by
  unfold cellTr
  rw [← (colEquiv α₀).sum_comp, Fintype.sum_prod_type]
  rfl

/-- An entry of `log 𝒞` in the coarse chart at `1`. -/
def entT (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (s : FreeLinkT K.b (K.fineSide Lc) N) :
    Field (Torus Lc) (Lie N) → ℝ :=
  coarseChart (fun V => logCfieldT K W0 V (Ustar V) s s) 1

/-- **The torus Ward identity for the cell-`0` trace of `log 𝒞` and a point mass.** -/
theorem torus_lam_zero (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ : ℝ}
    (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀) (hr₀8 : 8 * r₀ ≤ K.δ₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {Ustar₀ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r'₀) → IsCriticalT K (W 0) r₀ V (Ustar₀ V))
    (hC2 : ∀ a : FreeIdx K.b N, ContDiffAt ℝ 2
      (entT K (W 0) Ustar₀ (sT K Lc a)) 0)
    (x : Pt ℤ) (e' : Link ℤ) (Z Y : Lie N) :
    ∑ i : Dir, (-(1 / 2) * ∑ a : FreeIdx K.b N,
        dirDeriv (entT K (W 0) Ustar₀ (sT K Lc a)) 0
          ![projLink Lc (x - unit i, i), projLink Lc e'] ![Z, Y] -
      -(1 / 2) * ∑ a : FreeIdx K.b N,
        dirDeriv (entT K (W 0) Ustar₀ (sT K Lc a)) 0
          ![projLink Lc (x, i), projLink Lc e'] ![Z, Y]) = 0 := by
  rcases isEmpty_or_nonempty (LieIdx N) with hE | ⟨⟨α₀⟩⟩
  · have : IsEmpty (FreeIdx K.b N) := ⟨fun a => hE.false a.1.2.2⟩
    simp
  set v : Field (Torus Lc) (Lie N) := atLink (projLink Lc e') Y
  have hd : ∀ a (l : Link (Torus Lc)), dirDeriv (entT K (W 0) Ustar₀ (sT K Lc a)) 0 ![l, projLink Lc e'] ![Z, Y] =
      fderiv ℝ (fderiv ℝ (entT K (W 0) Ustar₀ (sT K Lc a))) 0 (atLink l Z) v := fun a l =>
        YMFlow.Lib.Laplace.dirDeriv_two _ _ (hC2 a) _ _ _ _
  simp only [hd]
  have hG : (fun B => tTor K (W 0) Ustar₀ (fun i : {a : FreeIdx K.b N // a.1.2.2 = α₀} => sT K Lc i.1)
      (expField B)) = fun B => ∑ a ∈ Finset.univ, entT K (W 0) Ustar₀ (sT K Lc a) B := by
    funext B
    simp only [tTor, cellTr_sT, entT, YMFlow.Lib.Critical.coarseChart_one]
  have hGC : ContDiffAt ℝ 2 (fun B => ∑ a ∈ Finset.univ, entT K (W 0) Ustar₀ (sT K Lc a) B) 0 :=
    ContDiffAt.sum fun a _ => hC2 a
  have hsum := fderiv2_sum (Finset.univ : Finset (FreeIdx K.b N)) (fun a _ => hC2 a)
  have hsym := (hGC.isSymmSndFDerivAt (by simp)).eq
  have hw := torus_ward_fam hN H hB₀ hr₀ hr'₀ hr₀8 hcrit hT₀ _ (hG ▸ hGC) (Pi.single (proj Lc x) Z) v
  rw [hG, hsym, hsum, grad_single] at hw
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, map_sub, sub_apply] at hw
  simp only [YMFlow.Lib.Misc.proj_sub, YMFlow.Lib.Misc.proj_unit, projLink_mk, ← mul_sub]
  rw [← Finset.mul_sum, hw, mul_zero]

end YMFlow.M2.Proofs.FixedField.P1
