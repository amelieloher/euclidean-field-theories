module

public import YMFlow.M1.Proofs.Fluctuation.PullSym
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01

/-!
# Statement 4.9(iii): `K'` is invariant under the point symmetries if `K` is (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- A function on points with finite support. -/
def FS (g : Pt ℤ → ℝ) : Prop := ∃ S : Finset (Pt ℤ), ∀ x, g x ≠ 0 → x ∈ S

theorem FS_sub {g g' : Pt ℤ → ℝ} (h : FS g) (h' : FS g') : FS fun x => g x - g' x := by
  classical
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  refine ⟨S ∪ S', fun x hx => ?_⟩
  by_cases h1 : g x = 0
  · exact Finset.mem_union_right _ (hS' x fun h2 => hx (by show g x - g' x = 0; rw [h1, h2, sub_self]))
  · exact Finset.mem_union_left _ (hS x h1)

theorem FS_neg {g : Pt ℤ → ℝ} (h : FS g) : FS fun x => -g x := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun x hx => hS x fun h0 => hx (by show -g x = 0; rw [h0, neg_zero])⟩

theorem FS_comp (σ : PointSym) {g : Pt ℤ → ℝ} (h : FS g) : FS fun x => g (Lib.Misc.papp σ x) := by
  classical
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image (Lib.Misc.papp (inversePointSym σ)), fun x hx => ?_⟩
  exact Finset.mem_image.2 ⟨Lib.Misc.papp σ x, hS _ hx, Lib.Misc.papp_inv σ x⟩

theorem FS_bar {b : ℕ} (hb : 1 ≤ b) {g : Pt ℤ → ℝ} (h : FS g) : FS (Lib.Misc.bar b g) := by
  classical
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨S, hS⟩ := h
  refine ⟨S.biUnion fun y => (Fintype.piFinset fun _ : Dir => Finset.Ico (0 : ℤ) b).image
    fun r => coarseZ b y + r, fun x hx => ?_⟩
  refine Finset.mem_biUnion.2 ⟨fun α => x α / (b : ℤ), hS _ hx, Finset.mem_image.2
    ⟨Lib.Misc.modP b x, Fintype.mem_piFinset.2 fun l => Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩, ?_⟩⟩
  funext l
  simp only [Pi.add_apply, coarseZ, Lib.Misc.modP]
  have := Int.emod_add_mul_ediv (x l) b
  linarith

theorem FS_chi (p : BlockParams) (hb : 1 ≤ p.b) (A : Link ℤ →₀ ℝ) : FS (chiP p ⇑A) := by
  classical
  have hb0 : (p.b : ℤ) ≠ 0 := by exact_mod_cast (show p.b ≠ 0 by omega)
  refine ⟨(A.support ×ˢ ballLinks (p.R₀ * p.b)).image fun ef => fun l => (ef.1.1 l - ef.2.1 l) / (p.b : ℤ),
    fun y hy => ?_⟩
  unfold chiP at hy
  obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hA : A (f.1 + coarseZ p.b y, f.2) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  refine Finset.mem_image.2 ⟨((f.1 + coarseZ p.b y, f.2), f),
    Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 hA, hf⟩, ?_⟩
  funext l
  simp only [Pi.add_apply, coarseZ, add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ hb0

/-- A function with finite support as a finitely supported function. -/
def toFin (g : Pt ℤ → ℝ) (h : FS g) : Pt ℤ →₀ ℝ :=
  Finsupp.ofSupportFinite g (by
    obtain ⟨S, hS⟩ := h
    exact S.finite_toSet.subset fun x hx => hS x hx)

/-- The pull of a finitely supported field. -/
def spullF (σ : PointSym) (A : Link ℤ →₀ ℝ) : Link ℤ →₀ ℝ :=
  Finsupp.ofSupportFinite (spull σ ⇑A) (by
    classical
    refine (A.support.image (Lib.LatticeSym.linkMap (inversePointSym σ))).finite_toSet.subset fun e he => ?_
    have h : A (Lib.LatticeSym.linkMap σ e) ≠ 0 := fun h0 => he (by simp [spull, h0])
    exact Finset.mem_image.2 ⟨Lib.LatticeSym.linkMap σ e, Finsupp.mem_support_iff.2 h, Lib.LatticeSym.lk_inv_lk σ e⟩)

theorem spullF_coe (σ : PointSym) (A : Link ℤ →₀ ℝ) : ⇑(spullF σ A) = spull σ ⇑A := rfl

theorem spull_sq (σ : PointSym) (X : Field ℤ ℝ) (e : Link ℤ) :
    spull σ X e ^ 2 = X (lmapE σ e) ^ 2 := by
  simp only [spull, mul_pow, sq (Lib.LatticeSym.sg σ e), Lib.LatticeSym.sg_sq, one_mul]; rfl

theorem l2sq_spull (σ : PointSym) (X : Field ℤ ℝ) : l2sq (spull σ X) = l2sq X := by
  unfold l2sq
  simp only [spull_sq]
  exact (lmapE σ).tsum_eq fun e => X e ^ 2

theorem memℓ2_spull (σ : PointSym) {X : Field ℤ ℝ} (h : Memℓ2 X) : Memℓ2 (spull σ X) := by
  unfold Memℓ2 at h ⊢
  simp only [spull_sq]
  exact (lmapE σ).summable_iff.2 h

theorem pair_spull {K : Kern} (hK : ∀ σ, Kern.pull σ K = K) (σ : PointSym) (A : Link ℤ →₀ ℝ) :
    K.pair (spull σ ⇑A) (spull σ ⇑A) = K.pair ⇑A ⇑A := by
  classical
  rw [← spullF_coe, Kern.pair_eq_quad, Kern.pair_eq_quad]
  have hsub : (spullF σ A).support ⊆ A.support.image (Lib.LatticeSym.linkMap (inversePointSym σ)) := by
    intro e he
    have h : A (Lib.LatticeSym.linkMap σ e) ≠ 0 := fun h0 => (Finsupp.mem_support_iff.1 he) (by
      rw [spullF_coe]; simp [spull, h0])
    exact Finset.mem_image.2 ⟨Lib.LatticeSym.linkMap σ e, Finsupp.mem_support_iff.2 h, Lib.LatticeSym.lk_inv_lk σ e⟩
  rw [Lib.Misc.quad_eq_sum_superset K _ _ hsub]
  have hinj : ∀ x ∈ A.support, ∀ y ∈ A.support, Lib.LatticeSym.linkMap (inversePointSym σ) x = Lib.LatticeSym.linkMap (inversePointSym σ) y → x = y :=
    fun x _ y _ h => (lmapE (inversePointSym σ)).injective h
  rw [Finset.sum_image hinj]
  unfold Kern.quad
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun g' _ => ?_
  have hKg : K g g' = Lib.LatticeSym.sg (inversePointSym σ) g * Lib.LatticeSym.sg (inversePointSym σ) g' * K (Lib.LatticeSym.linkMap (inversePointSym σ) g) (Lib.LatticeSym.linkMap (inversePointSym σ) g') := by
    conv_lhs => rw [← hK (inversePointSym σ)]
    rfl
  rw [spullF_coe, hKg]
  simp only [spull, Lib.LatticeSym.sg_lk_inv, Lib.LatticeSym.lk_lk_inv]
  ring

namespace KData

variable {K : Kern} (G : Lib.Misc.KData K)
include G

theorem stepInf_spull_le (hK : ∀ σ, Kern.pull σ K = K) (p : BlockParams) (hb : 1 ≤ p.b)
    (hg : TbGrad p) (σ : PointSym) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepInf p K (spull σ B) ≤ stepInf p K B := by
  refine (YMFlow.M1.Fluctuation.KData.le_stepInf G) p hb B hB fun A _ => ?_
  set A1 := spullF σ A
  set μ : Pt ℤ → ℝ := fun y => chiP p (spull σ ⇑A) y - chiP p ⇑A (Lib.Misc.papp σ y)
  have hμ : FS μ := FS_sub (FS_chi p hb A1) (FS_comp σ (FS_chi p hb A))
  set lam := toFin (Lib.Misc.bar p.b fun y => -μ y) (FS_bar hb (FS_neg hμ))
  have hE := (YMFlow.M1.Fluctuation.KData.energy_add_grad G) p (spull σ B) ⇑A1 (Lib.Poly.memℓ2_finsupp A1) lam
  have hT : p.Tb (grad ⇑lam) = grad fun y => -μ y := by
    rw [hg]
    congr 1
    funext y
    show Lib.Misc.bar p.b (fun y => -μ y) (coarseZ p.b y) = _
    exact bar_coarse hb _ y
  have hT1 : p.Tb ⇑A1 = spull σ (p.Tb ⇑A) + grad μ := Tb_spull p σ ⇑A
  have hM := (YMFlow.M1.Fluctuation.KData.stepInf_le G) p hb hg (spull σ B) (memℓ2_spull σ hB) _
    (Lib.Misc.memℓ2_add (Lib.Poly.memℓ2_finsupp A1) (memℓ2_grad lam))
  rw [hE, hT, hT1] at hM
  have hX : spull σ B - (spull σ (p.Tb ⇑A) + grad μ) - (grad fun y => -μ y) =
      spull σ (B - p.Tb ⇑A) := by
    funext e; simp only [spull, grad, Pi.sub_apply, Pi.add_apply]; ring
  rw [hX, l2sq_spull, spullF_coe, pair_spull hK σ A] at hM
  unfold stepEnergy
  exact hM

theorem stepInf_spull (hK : ∀ σ, Kern.pull σ K = K) (p : BlockParams) (hb : 1 ≤ p.b)
    (hg : TbGrad p) (σ : PointSym) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepInf p K (spull σ B) = stepInf p K B := by
  refine le_antisymm ((YMFlow.M1.Fluctuation.KData.stepInf_spull_le G) hK p hb hg σ B hB) ?_
  have := (YMFlow.M1.Fluctuation.KData.stepInf_spull_le G) hK p hb hg (inversePointSym σ) (spull σ B) (memℓ2_spull σ hB)
  rwa [spull_spull] at this

end KData

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem Q_polar (x y : Lib.Misc.LL) (s t : ℝ) :
    D.Q (s • x + t • y) - D.Q (s • x) - D.Q (t • y) = s * t * (D.Q (x + y) - D.Q x - D.Q y) := by
  have h1 : inner ℝ (D.Tad y) (D.Γop (D.Tad x)) = inner ℝ (D.Tad x) (D.Γop (D.Tad y)) := by
    rw [real_inner_comm, D.Γop_symm]
  have h2 : inner ℝ y x = inner ℝ x y := real_inner_comm x y
  simp only [Q, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ← real_inner_self_eq_norm_sq, h1, h2]
  ring

end Setup

theorem spull_unit (σ : PointSym) (f : Link ℤ) :
    spull σ (unitField (Lib.LatticeSym.linkMap σ f)) = Lib.LatticeSym.sg σ f • unitField f := by
  funext e
  simp only [spull, unitField, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : e = f
  · subst h; simp
  · have : Lib.LatticeSym.linkMap σ e ≠ Lib.LatticeSym.linkMap σ f := fun h' => h ((lmapE σ).injective h')
    simp [h, this]

theorem memℓ2_unit (e : Link ℤ) : Memℓ2 (unitField e) := by
  have := Lib.Poly.memℓ2_finsupp (Finsupp.single e (1 : ℝ))
  rwa [Finsupp.single_eq_pi_single] at this

theorem memℓ2_smul {X : Field ℤ ℝ} (s : ℝ) (h : Memℓ2 X) : Memℓ2 (s • X) := by
  have := Lib.Misc.memℓ2_coe (s • Lib.Misc.ofF X h)
  rwa [lp.coeFn_smul] at this

/-- `K'` is invariant under the point symmetries if `K` is. -/
theorem prime_pull {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)
    (hK : ∀ σ, Kern.pull σ K = K) (hg : TbGrad p) (σ : PointSym) :
    Kern.pull σ (K.prime p) = K.prime p := by
  have hb := D.hb
  have hq : ∀ (B : Field ℤ ℝ) (hB : Memℓ2 B), stepInf p K B = D.Q (Lib.Misc.ofF B hB) / 2 :=
    fun B hB => D.stepInf_eq B hB
  funext f f'
  set s := Lib.LatticeSym.sg σ f
  set s' := Lib.LatticeSym.sg σ f'
  set u := Lib.Misc.ofF (unitField f) (memℓ2_unit f)
  set u' := Lib.Misc.ofF (unitField f') (memℓ2_unit f')
  have hss : s * s = 1 := Lib.LatticeSym.sg_sq σ f
  have hss' : s' * s' = 1 := Lib.LatticeSym.sg_sq σ f'
  have e1 : stepInf p K (unitField (Lib.LatticeSym.linkMap σ f) + unitField (Lib.LatticeSym.linkMap σ f')) = D.Q (s • u + s' • u') / 2 := by
    rw [← (YMFlow.M1.Fluctuation.KData.stepInf_spull G) hK p hb hg σ _ (Lib.Misc.memℓ2_add (memℓ2_unit _) (memℓ2_unit _)), spull_add,
      spull_unit, spull_unit,
      hq _ (Lib.Misc.memℓ2_add (memℓ2_smul s (memℓ2_unit f)) (memℓ2_smul s' (memℓ2_unit f')))]
    congr 2
  have e2 : stepInf p K (unitField (Lib.LatticeSym.linkMap σ f)) = D.Q (s • u) / 2 := by
    rw [← (YMFlow.M1.Fluctuation.KData.stepInf_spull G) hK p hb hg σ _ (memℓ2_unit _), spull_unit,
      hq _ (memℓ2_smul s (memℓ2_unit f))]
    congr 2
  have e3 : stepInf p K (unitField (Lib.LatticeSym.linkMap σ f')) = D.Q (s' • u') / 2 := by
    rw [← (YMFlow.M1.Fluctuation.KData.stepInf_spull G) hK p hb hg σ _ (memℓ2_unit _), spull_unit,
      hq _ (memℓ2_smul s' (memℓ2_unit f'))]
    congr 2
  have e4 : stepInf p K (unitField f + unitField f') = D.Q (u + u') / 2 := by
    rw [hq _ (Lib.Misc.memℓ2_add (memℓ2_unit f) (memℓ2_unit f'))]
    congr 2
  have e5 : stepInf p K (unitField f) = D.Q u / 2 := hq _ _
  have e6 : stepInf p K (unitField f') = D.Q u' / 2 := hq _ _
  have hP := D.Q_polar u u' s s'
  show s * s' * K.prime p (Lib.LatticeSym.linkMap σ f) (Lib.LatticeSym.linkMap σ f') = K.prime p f f'
  unfold Kern.prime
  rw [e1, e2, e3, e4, e5, e6]
  have : s * s' * (D.Q (s • u + s' • u') / 2 - D.Q (s • u) / 2 - D.Q (s' • u') / 2) =
      s * s * (s' * s') * ((D.Q (u + u') - D.Q u - D.Q u') / 2) := by
    rw [show D.Q (s • u + s' • u') / 2 - D.Q (s • u) / 2 - D.Q (s' • u') / 2 =
      (D.Q (s • u + s' • u') - D.Q (s • u) - D.Q (s' • u')) / 2 by ring, hP]
    ring
  rw [this, hss, hss']
  ring

end YMFlow.M1.Fluctuation
