module

public import YMFlow.M3.Proofs.FieldEnergyS.GKer
public import YMFlow.M3.Proofs.FieldEnergyS.VertD
public import YMFlow.Lib.Poly.Poly02

/-!
# l.fieldenergy, Part B: the kernels `𝒟_U(0)` and their derivatives in `A` along a path (B:29, B:313)

`𝒟_{exp B}(A)(i,φ)` and its derivatives in `A` at `0` are functions of `B_e` at one link, which vanish unless `φ` is at an
end of it (`FK`, `gDer_eq`). With the labels of the derivatives at the same link (`KD`, the only case where they do not
vanish) they are kernels whose derivatives in `B` at `0` are bounded and local (`KDC_bound`) and equal those of `ℤ⁴` at
fixed labels on large tori (`KDC_tendsto`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## Functions of one link -/

/-- The derivatives of a function of the field at one link. -/
theorem dirDeriv_at_link {R : Type} [DecidableEq R] {F : Lie N → ℝ} (e : Link R) {n : ℕ} (hF : ContDiffAt ℝ n F 0)
    (es : Fin n → Link R) (Ys : Fin n → Lie N) :
    dirDeriv (fun B : Field R (Lie N) => F (B e)) 0 es Ys =
      iteratedFDeriv ℝ n F 0 fun r => atLink (es r) (Ys r) e := by
  set Λ : (Fin n → ℝ) →L[ℝ] Lie N :=
    ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).smulRight (atLink (es r) (Ys r) e) with hΛ
  have hΛa : ∀ t, Λ t = ∑ r, t r • atLink (es r) (Ys r) e := fun t => by simp [hΛ]
  have e1 : (fun t : Fin n → ℝ => F (((0 : Field R (Lie N)) + ∑ r, t r • atLink (es r) (Ys r)) e)) = F ∘ Λ := by
    funext t
    simp only [Function.comp_apply, hΛa, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply]
  have hF' : ContDiffAt ℝ n F (Λ 0) := by rw [map_zero]; exact hF
  unfold dirDeriv
  rw [e1, YMFlow.Lib.Critical.iteratedFDeriv_comp_right_at Λ hF', map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  rw [hΛa, Finset.sum_eq_single r (fun r' _ h => by simp [h]) (by simp)]
  simp

/-- The derivative of order `d` in `a` at `0` of the kernel `g(a, β)` of `𝒟_{exp β}(a)` at one link. -/
def FK {d : ℕ} (u v Y : Lie N) (w : Fin d → Lie N) (β : Lie N) : ℝ :=
  iteratedFDeriv ℝ d (gK u v Y) (0, β) fun r => (w r, 0)

theorem contDiffAt_FK {d : ℕ} (u v Y : Lie N) (w : Fin d → Lie N) (n : ℕ) : ContDiffAt ℝ n (FK u v Y w) 0 := by
  have hg : ContDiffAt ℝ (n + d : ℕ) (gK u v Y) ((0 : Lie N), (0 : Lie N)) := contDiffAt_gK u v _ (n + d)
  have h2 : ContDiffAt ℝ n (iteratedFDeriv ℝ d (gK u v Y)) ((0 : Lie N), (0 : Lie N)) :=
    hg.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  have h3 : ContDiffAt ℝ n (fun β => iteratedFDeriv ℝ d (gK u v Y) ((0 : Lie N), β)) (0 : Lie N) :=
    ContDiffAt.comp (g := iteratedFDeriv ℝ d (gK u v Y)) (0 : Lie N) h2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Lie N × Lie N) ℝ fun r => (w r, 0)).contDiff.contDiffAt.comp
    (0 : Lie N) h3

theorem FK_zero {d : ℕ} (Y : Lie N) (w : Fin d → Lie N) : FK 0 0 Y w = 0 := by
  have h : gK (0 : Lie N) 0 Y = 0 := by
    funext q
    simp [gK, dP, YMFlow.Lib.SUChart.expSU_zero']
  funext β
  unfold FK
  rw [h]
  simp

/-- The colour of a label at a place. -/
def atP {X : Type} (x : X) (φ : X × LieIdx N) : Option (LieIdx N) := if φ.1 = x then some φ.2 else none

theorem atP_congr {X X' : Type} {x : X} {x' : X'} {φ : X × LieIdx N} {φ' : X' × LieIdx N}
    (h : φ.1 = x ↔ φ'.1 = x') (h2 : φ.2 = φ'.2) : atP x φ = atP x' φ' := by
  unfold atP
  simp only [h, h2]

theorem ob_atP {X : Type} [DecidableEq X] (x : X) (φ : X × LieIdx N) :
    (Pi.single φ.1 (lieBasis N φ.2) : X → Lie N) x = ob (atP x φ) := by
  unfold atP
  by_cases h : φ.1 = x
  · subst h; simp [ob]
  · simp [ob, h]

section Lattice

variable {R : Type} [CommRing R] [DecidableEq R]

/-- The derivative of `A ↦ 𝒟_{exp B}(A)(i,φ)` at `0` at the labels `is`. -/
def gDer {d : ℕ} (is : Fin d → Link R × LieIdx N) (i : Link R × LieIdx N) (φ : Pt R × LieIdx N)
    (B : Field R (Lie N)) : ℝ :=
  dirDeriv (fun A => gaugeDKer (expField B) A i φ) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2

omit [DecidableEq R] in
theorem gaugeDKer_psi (i : Link R × LieIdx N) (φ : Pt R × LieIdx N) : ∃ ψ : Pt R → Lie N,
    (∀ B A : Field R (Lie N), gaugeDKer (expField B) A i φ =
      inner ℝ (lieBasis N i.2) (gaugeDerivD (expField B) A ψ i.1)) ∧ ∀ x, ψ x = ob (atP x φ) := by
  refine ⟨fun x => (Pi.single φ.1 (lieBasis N φ.2) : Pt R → Lie N) x, fun B A => rfl, fun x => ?_⟩
  exact ob_atP x φ

theorem gDer_eq {d : ℕ} (is : Fin d → Link R × LieIdx N) (i : Link R × LieIdx N) (φ : Pt R × LieIdx N)
    (B : Field R (Lie N)) : gDer is i φ B =
      FK (ob (atP i.1.1 φ)) (ob (atP i.1.tgt φ)) (lieBasis N i.2) (fun r => ob (atP i.1 (is r))) (B i.1) := by
  have hK : ∀ A : Field R (Lie N), gaugeDKer (expField B) A i φ =
      gK (ob (atP i.1.1 φ)) (ob (atP i.1.tgt φ)) (lieBasis N i.2) (A i.1, B i.1) := by
    obtain ⟨ψ, h, hψ⟩ := gaugeDKer_psi (R := R) i φ
    intro A
    rw [h, ← hψ, ← hψ]; rfl
  have hat := contDiffAt_gK_at (ob (atP i.1.1 φ)) (ob (atP i.1.tgt φ)) (lieBasis N i.2) (B i.1) d
  have hc : ContDiffAt ℝ d (fun a => gK (ob (atP i.1.1 φ)) (ob (atP i.1.tgt φ)) (lieBasis N i.2) (a, B i.1)) 0 :=
    ContDiffAt.comp (g := gK _ _ _) (0 : Lie N) hat (contDiffAt_id.prodMk contDiffAt_const)
  unfold gDer
  simp only [hK]
  rw [dirDeriv_at_link (F := fun a => gK (ob (atP i.1.1 φ)) (ob (atP i.1.tgt φ)) (lieBasis N i.2) (a, B i.1)) i.1 hc,
    iter_partial hat]
  unfold FK
  congr 1
  funext r
  simp only [atLink, ob_atP]

/-- The kernel with all labels at the link of the row: `sel` gives the colours of the derivatives and of the value. -/
def KD {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (j : Link R × LieIdx N) (φ : Pt R × LieIdx N)
    (B : Field R (Lie N)) : ℝ :=
  gDer (fun r => (j.1, (sel j.2).1 r)) (j.1, (sel j.2).2) φ B

/-- The derivatives of `KD`, as a function of finitely many data. -/
def VK {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (n : ℕ) (p p' : Option (LieIdx N)) (α : LieIdx N)
    (q : Fin n → Option (LieIdx N)) : ℝ :=
  iteratedFDeriv ℝ n (FK (ob p) (ob p') (lieBasis N (sel α).2) fun r => lieBasis N ((sel α).1 r)) 0 fun r => ob (q r)

theorem KD_eq {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (j : Link R × LieIdx N)
    (φ : Pt R × LieIdx N) : KD sel j φ = fun B => FK (ob (atP j.1.1 φ)) (ob (atP j.1.tgt φ))
      (lieBasis N (sel j.2).2) (fun r => lieBasis N ((sel j.2).1 r)) (B j.1) := by
  funext B
  unfold KD
  rw [gDer_eq]
  simp [atP, ob]

theorem cfT_KD {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (j : Link R × LieIdx N)
    (φ : Pt R × LieIdx N) (n : ℕ) (ℓ : Fin n → Link R × LieIdx N) :
    YMFlow.Lib.Critical.cfT (KD sel j φ) n ℓ = VK sel n (atP j.1.1 φ) (atP j.1.tgt φ) j.2 fun r => atP j.1 (ℓ r) := by
  unfold YMFlow.Lib.Critical.cfT
  rw [KD_eq, dirDeriv_at_link j.1 (contDiffAt_FK _ _ _ _ n)]
  unfold VK
  congr 1
  funext r
  simp only [atLink, ob_atP]

end Lattice

theorem VK_none {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (n : ℕ) (α : LieIdx N)
    (q : Fin n → Option (LieIdx N)) : VK sel n none none α q = 0 := by
  unfold VK
  rw [show (ob none : Lie N) = 0 from rfl, FK_zero]
  simp

theorem VK_coord {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (n : ℕ) (p p' : Option (LieIdx N))
    (α : LieIdx N) (q : Fin n → Option (LieIdx N)) (r : Fin n) (hr : q r = none) : VK sel n p p' α q = 0 :=
  ContinuousMultilinearMap.map_coord_zero _ r (by rw [hr]; rfl)

theorem VK_bound {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ 2, ∀ p p' α q, |VK sel n p p' α q| ≤ C := by
  have h : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p p' α q, |VK sel n p p' α q| ≤ C := fun n => by
    obtain ⟨C, hC⟩ := Finite.exists_le (fun x : Option (LieIdx N) × Option (LieIdx N) × LieIdx N ×
      (Fin n → Option (LieIdx N)) => |VK sel n x.1 x.2.1 x.2.2.1 x.2.2.2|)
    exact ⟨max C 0, le_max_right _ _, fun p p' α q => (hC (p, p', α, q)).trans (le_max_left _ _)⟩
  choose C hC hb using h
  refine ⟨C 0 + C 1 + C 2, by linarith [hC 0, hC 1, hC 2], fun n hn p p' α q => (hb n p p' α q).trans ?_⟩
  interval_cases n <;> linarith [hC 0, hC 1, hC 2]

theorem pdist_tgt_T {L : ℕ+} (e : Link (Torus L)) : pdist e.1 e.tgt ≤ 1 := by
  have h1 : e.1 = proj L (YMFlow.Lib.Torus.lft e.1) := (YMFlow.Lib.Torus.proj_lft _).symm
  have h2 : e.tgt = proj L (YMFlow.Lib.Torus.lft e.1 + unit e.2) := by
    rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, ← h1]; rfl
  have h3 : pdist e.1 e.tgt = pdist (proj L (YMFlow.Lib.Torus.lft e.1))
      (proj L (YMFlow.Lib.Torus.lft e.1 + unit e.2)) := by rw [← h1, ← h2]
  rw [h3]
  refine (YMFlow.Lib.LatticeSym.pdist_proj_le L _ _).trans (Finset.sup_le fun k _ => ?_)
  have := YMFlow.Lib.Torus.natAbs_unit_le e.2 k
  have e3 : YMFlow.Lib.Torus.lft e.1 k - (YMFlow.Lib.Torus.lft e.1 + (unit e.2 : Pt ℤ)) k = -(unit e.2 : Pt ℤ) k := by
    simp
  rw [e3]
  simpa [CoordAbs.cabs] using this

section Seq

variable {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {d : ℕ}
  (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N)

/-- The bound of the derivatives of `KD`. -/
theorem KDC_bound {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m j φ,
    YMFlow.Lib.Critical.CfB (fun n ℓ => YMFlow.Lib.Critical.cfT (KD sel j φ) n ℓ) (YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m j) a
      (C * Real.exp (-(a * YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (gSys N hL) m j φ))) := by
  obtain ⟨C, hC, hb⟩ := VK_bound sel
  refine ⟨C * Real.exp a, by positivity, fun m j φ n hn ℓ => ?_⟩
  have h0 : 0 ≤ C * Real.exp a * Real.exp (-(a * YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (gSys N hL) m j φ)) *
      Real.exp (-(a * ∑ r, YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m j (ℓ r))) := by positivity
  show |YMFlow.Lib.Critical.cfT (KD sel j φ) n ℓ| ≤ _
  rw [cfT_KD]
  by_cases h1 : ∃ r, atP j.1 (ℓ r) = none
  · obtain ⟨r, hr⟩ := h1
    rw [VK_coord sel n _ _ _ _ r hr, abs_zero]; exact h0
  push Not at h1
  have hℓ : ∀ r, (ℓ r).1 = j.1 := fun r => by
    by_contra h; exact h1 r (if_neg h)
  by_cases h2 : φ.1 = j.1.1 ∨ φ.1 = j.1.tgt
  · have hd : YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (gSys N hL) m j φ ≤ 1 := by
      unfold YMFlow.Lib.Critical.dT
      show ((pdist j.1.1 φ.1 : ℕ) : ℝ) ≤ 1
      rcases h2 with h2 | h2 <;> rw [h2]
      · rw [YMFlow.Lib.Poly.pdist_self']; norm_num
      · exact_mod_cast pdist_tgt_T j.1
    have hs : ∑ r, YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m j (ℓ r) = 0 := Finset.sum_eq_zero fun r _ => by
      unfold YMFlow.Lib.Critical.dT
      show ((pdist j.1.1 (ℓ r).1.1 : ℕ) : ℝ) = 0
      rw [hℓ r, YMFlow.Lib.Poly.pdist_self']; norm_num
    rw [hs, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add]
    refine (hb n hn _ _ _ _).trans (le_mul_of_one_le_right hC (Real.one_le_exp ?_))
    nlinarith
  · push Not at h2
    have e1 : atP j.1.1 φ = none := if_neg h2.1
    have e2 : atP j.1.tgt φ = none := if_neg h2.2
    rw [e1, e2, VK_none, abs_zero]; exact h0

theorem atP_pt_ev (x : Pt ℤ) (φ : GLab N) :
    ∀ᶠ m in atTop, atP (proj (L m) x) ((gSys N hL).pr m φ) = atP x φ := by
  filter_upwards [YMFlow.Lib.Critical.proj_eq_ev hL φ.1 x] with m hm
  exact atP_congr hm rfl

theorem atP_link_ev (e : Link ℤ) (ℓ : FLab N) :
    ∀ᶠ m in atTop, atP (projLink (L m) e) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) = atP e ℓ := by
  filter_upwards [YMFlow.Lib.Critical.proj_eq_ev hL ℓ.1.1 e.1] with m hm
  have : projLink (L m) ℓ.1 = projLink (L m) e ↔ ℓ.1 = e := by
    unfold projLink
    rw [Prod.mk.injEq, hm, Prod.ext_iff]
  exact atP_congr this rfl

theorem KDC_tendsto (n : ℕ) (ℓ : Fin n → FLab N) (j : FLab N) (φ : GLab N) :
    Tendsto (fun m => YMFlow.Lib.Critical.cfT (KD sel ((YMFlow.Lib.Critical.fSys N hL).pr m j) ((gSys N hL).pr m φ)) n fun r => (YMFlow.Lib.Critical.fSys N hL).pr m (ℓ r)) atTop
      (𝓝 (YMFlow.Lib.Critical.cfT (KD sel j φ) n ℓ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [atP_pt_ev hL j.1.1 φ, atP_pt_ev hL j.1.tgt φ, eventually_all.2 fun r => atP_link_ev hL j.1 (ℓ r)]
    with m h1 h2 h3
  rw [cfT_KD, cfT_KD]
  have e2 : ((YMFlow.Lib.Critical.fSys N hL).pr m j).1.tgt = proj (L m) j.1.tgt := YMFlow.Lib.Misc.projLink_tgt (L m) j.1
  have e1 : ((YMFlow.Lib.Critical.fSys N hL).pr m j).1.1 = proj (L m) j.1.1 := rfl
  have e3 : ((YMFlow.Lib.Critical.fSys N hL).pr m j).1 = projLink (L m) j.1 := rfl
  rw [e2, e1, e3, h1, h2, funext h3]
  rfl

/-- The smoothness of `KD` in the field of a torus. -/
theorem KD_smooth {L : ℕ+} (j : FLabT L N) (φ : GLabT L N) (n : ℕ) : ContDiffAt ℝ n (KD sel j φ) 0 := by
  rw [KD_eq]
  exact ContDiffAt.comp (g := FK _ _ _ _) (0 : Field (Torus L) (Lie N)) (contDiffAt_FK _ _ _ _ n)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) j.1).contDiff.contDiffAt)

variable {a θ M : ℝ} {v : ∀ m, ℕ → FLabT (L m) N → ℝ} {u : ℕ → FLab N → ℝ}

theorem DJ_Dec (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N hL) θ M v) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N hL) (gSys N hL) a θ (2 * (M + 1)) fun m n j φ => YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT (KD sel j φ)) (v m) n := by
  obtain ⟨C, hC, hb⟩ := KDC_bound hL sel ha0
  exact YMFlow.Lib.Critical.ins_Dec _ _ (YMFlow.Lib.Critical.fSys N hL) hθ hM ha (YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL)) (fun _ _ _ => Nat.cast_nonneg _)
    (fun m => YMFlow.Lib.Critical.nT_le_add (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m) hC (Eventually.of_forall hb) hv

theorem DJ_Cvg (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N hL) θ M v)
    (cv : YMFlow.Lib.Critical.UCvg (YMFlow.Lib.Critical.fSys N hL) v u) :
    YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N hL) (gSys N hL) (fun m n j φ => YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT (KD sel j φ)) (v m) n)
      fun n j φ => YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT (KD sel j φ)) u n := by
  obtain ⟨C, hC, hb⟩ := KDC_bound hL sel ha0
  exact YMFlow.Lib.Critical.ins_Cvg _ _ (YMFlow.Lib.Critical.fSys N hL) ha0 hθ hM ha (YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL)) (fun _ _ _ => Nat.cast_nonneg _)
    (fun m => YMFlow.Lib.Critical.nT_le_add (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m) hC (Eventually.of_forall hb) hv cv
    fun n _ ℓ j φ => KDC_tendsto hL sel n ℓ j φ

end Seq

end YMFlow.M3.Proofs.FieldEnergyS
