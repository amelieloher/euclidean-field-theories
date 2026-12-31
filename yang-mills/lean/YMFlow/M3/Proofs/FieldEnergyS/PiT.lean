module

public import YMFlow.M3.Proofs.FieldEnergyS.DLoc
public import YMFlow.Lib.Critical.RY4

/-!
# l.fieldenergy, Part B: `𝒩_U` and `Π_𝔨` along a path on the tori (B:29, B:69)

`FPath`: a path of fields `γ(s)`, `γ(0) = 0`, on every torus of the sequence, whose first two coefficients grow slowly and
converge to `u`. For a family of functions `F` of the field, `TJ F γ` are its coefficients `[sⁿ]F(γ(s))`, `n ≤ 2`. Here:
the coefficients of `𝒩_{exp γ(s)}` and of `Π_𝔨` are decaying kernels and converge to the corresponding products on `ℤ⁴`
(`NJ`, `PiJ`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ → ℕ+}

/-! ## Products of power series of functions -/

theorem contDiffAt_tsum_fin {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite B] {f : B → E → ℝ} {x : E}
    {n : WithTop ℕ∞} (hf : ∀ j, ContDiffAt ℝ n (f j) x) : ContDiffAt ℝ n (fun s => ∑' j, f j s) x := by
  haveI := Fintype.ofFinite B
  simp only [tsum_fintype]
  exact ContDiffAt.sum fun j _ => hf j

/-! ## Paths -/

/-- The coefficients of a family of functions of the field along a path. -/
def TJ {J J' : ℕ → Type} (F : ∀ m, J m → J' m → Field (Torus (L m)) (Lie N) → ℝ)
    (γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)) (m n : ℕ) (i : J m) (j : J' m) : ℝ :=
  taylorCoeff n fun s => F m i j (γ m s)

section General

variable {I I' I'' : Type} {J J' J'' : ℕ → Type} {S : YMFlow.Lib.Critical.Sys L I J} {S' : YMFlow.Lib.Critical.Sys L I' J'} {S'' : YMFlow.Lib.Critical.Sys L I'' J''} {a θ M M' : ℝ}

/-- Rows put to zero where `P` holds. -/
def indR {A B : Type} (P : A → Prop) (t : ℕ → A → B → ℝ) (n : ℕ) (i : A) (j : B) : ℝ := if P i then 0 else t n i j

theorem Dec.indR {t : ∀ m, ℕ → J m → J' m → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (P : ∀ m, J m → Prop) :
    YMFlow.Lib.Critical.Dec S S' a θ M fun m => FieldEnergyS.indR (P m) (t m) := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, h.mono fun m hm n hn i j => ?_⟩
  change |if P m i then 0 else t m n i j| ≤ _
  split_ifs
  · rw [abs_zero]; exact mul_nonneg hD (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le
  · exact hm n hn i j

theorem Cvg.indR {t : ∀ m, ℕ → J m → J' m → ℝ} {u : ℕ → I → I' → ℝ} (h : YMFlow.Lib.Critical.Cvg S S' t u) (P : ∀ m, J m → Prop)
    {P' : I → Prop} (hP : ∀ m i, P m (S.pr m i) ↔ P' i) :
    YMFlow.Lib.Critical.Cvg S S' (fun m => FieldEnergyS.indR (P m) (t m)) (FieldEnergyS.indR P' u) := fun n hn i j => by
  unfold FieldEnergyS.indR
  simp only [hP]
  split_ifs
  · exact tendsto_const_nhds
  · exact h n hn i j

/-- The unit kernel. -/
def oneK {A : Type} (n : ℕ) (i j : A) : ℝ := if n = 0 ∧ i = j then 1 else 0

theorem oneK_Dec (hM : 0 ≤ M) (hθ : 0 ≤ θ) : YMFlow.Lib.Critical.Dec S S a θ M fun _ => oneK := by
  refine ⟨1, zero_le_one, Eventually.of_forall fun m n _ i j => ?_⟩
  change |if n = 0 ∧ i = j then (1 : ℝ) else 0| ≤ _
  split_ifs with h
  · obtain ⟨-, rfl⟩ := h
    have h0 : YMFlow.Lib.Critical.dT S S m i i = 0 := by unfold YMFlow.Lib.Critical.dT; rw [YMFlow.Lib.Poly.pdist_self']; norm_num
    rw [h0, abs_one, one_mul]
    unfold YMFlow.Lib.Critical.wE
    refine Real.one_le_exp ?_
    have := mul_nonneg (mul_nonneg hM hθ) (S.nT_nonneg m i)
    linarith
  · rw [abs_zero, one_mul]; exact (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le

theorem oneK_Cvg : YMFlow.Lib.Critical.Cvg S S (fun _ => oneK) oneK := fun n _ i j => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.lf_ev i, S.lf_ev j] with m hi hj
  unfold oneK
  have : S.pr m i = S.pr m j ↔ i = j := ⟨fun h => by rw [← hi, ← hj, h], fun h => by rw [h]⟩
  simp only [this]

theorem Dec.sub {t t' : ∀ m, ℕ → J m → J' m → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (h' : YMFlow.Lib.Critical.Dec S S' a θ M t') :
    YMFlow.Lib.Critical.Dec S S' a θ M fun m n i j => t m n i j - t' m n i j := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨D', hD', h'⟩ := h'
  refine ⟨D + D', by positivity, ?_⟩
  filter_upwards [h, h'] with m hm hm' n hn i j
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hm n hn i j) (hm' n hn i j))

theorem Cvg.sub {t t' : ∀ m, ℕ → J m → J' m → ℝ} {u u' : ℕ → I → I' → ℝ} (h : YMFlow.Lib.Critical.Cvg S S' t u) (h' : YMFlow.Lib.Critical.Cvg S S' t' u') :
    YMFlow.Lib.Critical.Cvg S S' (fun m n i j => t m n i j - t' m n i j) fun n i j => u n i j - u' n i j := fun n hn i j =>
  (h n hn i j).sub (h' n hn i j)

end General

instance (m : ℕ) : Finite (GLabT (L m) N) := inferInstance

section Gauge

variable {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- `𝒩_{exp B}` on the tori. -/
def NF (b : ℕ) (G : GaugeCond N T TT) (L : ℕ → ℕ+) (m : ℕ) (φ : GLabT (L m) N) (i : FLabT (L m) N)
    (B : Field (Torus (L m)) (Lie N)) : ℝ := gaugeNT (G.tgT (L m)) (G.onT (L m)) b (expField B) φ i

/-- `Π_𝔨` at `exp B` on the tori. -/
def PF (b : ℕ) (G : GaugeCond N T TT) (L : ℕ → ℕ+) (m : ℕ) (i j : FLabT (L m) N)
    (B : Field (Torus (L m)) (Lie N)) : ℝ := gaugeProjT (G.tgT (L m)) (G.onT (L m)) b (expField B) i j

/-- The selection of colours for the value `𝒟(0)`. -/
def sel0 (α : LieIdx N) : (Fin 0 → LieIdx N) × LieIdx N := (fun r => r.elim0, α)

theorem KD_sel0 {R : Type} [CommRing R] [DecidableEq R] (j : Link R × LieIdx N) (φ : Pt R × LieIdx N)
    (B : Field R (Lie N)) : KD sel0 j φ B = gaugeDKer (expField B) 0 j φ := by
  unfold KD gDer dirDeriv
  rw [iteratedFDeriv_zero_apply]
  simp [sel0]

theorem NF_eq (m : ℕ) (φ : GLabT (L m) N) (i : FLabT (L m) N) (B : Field (Torus (L m)) (Lie N)) :
    NF b G L m φ i B = if InCoarseT b φ.1 then 0 else ∑' τ : {τ : TT (L m) // (G.tgT (L m)).comp τ},
      (G.onT (L m)).inv (expField B) φ τ.1 * (G.onT (L m)).k (expField B) τ.1 i := by
  unfold NF gaugeNT
  split_ifs with h
  · rfl
  · have e := tsum_subtype {τ : TT (L m) | (G.tgT (L m)).comp τ} fun τ =>
      (G.onT (L m)).inv (expField B) φ τ * (G.onT (L m)).k (expField B) τ i
    refine Eq.trans (tsum_congr fun τ => ?_) e.symm
    simp [Set.indicator]

theorem PF_eq (m : ℕ) (i j : FLabT (L m) N) (B : Field (Torus (L m)) (Lie N)) :
    PF b G L m i j B = (if i = j then 1 else 0) - ∑' φ : GLabT (L m) N, KD sel0 i φ B * NF b G L m φ j B := by
  unfold PF gaugeProjT
  rw [tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [KD_sel0]
  unfold NF
  split_ifs with h
  · unfold gaugeNT; rw [if_pos h, mul_zero]
  · rfl

variable (h : GSeq b G L δ c C)
include h

theorem GSeq.NF_smooth (m : ℕ) (φ : GLabT (L m) N) (i : FLabT (L m) N) : ContDiffAt ℝ 2 (NF b G L m φ i) 0 := by
  haveI := h.ok.finite h.hL m
  have e : NF b G L m φ i = fun B => if InCoarseT b φ.1 then 0 else ∑' τ : {τ : TT (L m) // (G.tgT (L m)).comp τ},
      (G.onT (L m)).inv (expField B) φ τ.1 * (G.onT (L m)).k (expField B) τ.1 i := funext fun B => NF_eq m φ i B
  rw [e]
  split_ifs
  · exact contDiffAt_const
  · exact contDiffAt_tsum_fin fun τ => ((h.smooth m).2 φ τ.1 |>.of_le YMFlow.Lib.Critical.two_le_inf).mul
      ((h.smooth m).1 τ.1 i |>.of_le YMFlow.Lib.Critical.two_le_inf)

theorem GSeq.PF_smooth (m : ℕ) (i j : FLabT (L m) N) : ContDiffAt ℝ 2 (PF b G L m i j) 0 := by
  have e : PF b G L m i j = fun B => (if i = j then 1 else 0) -
      ∑' φ : GLabT (L m) N, KD sel0 i φ B * NF b G L m φ j B := funext fun B => PF_eq m i j B
  rw [e]
  exact contDiffAt_const.sub (contDiffAt_tsum_fin fun φ => (KD_smooth sel0 i φ 2).mul (h.NF_smooth m φ j))

variable {a θ M : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} {u : ℕ → FLab N → ℝ}

theorem FPath.comp_smooth {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} (p : YMFlow.Lib.Critical.FPath hL θ M γ u) :
    ∀ᶠ m in atTop, ∀ F : Field (Torus (L m)) (Lie N) → ℝ, ContDiffAt ℝ 2 F 0 →
      ContDiffAt ℝ 2 (fun s => F (γ m s)) 0 := by
  have := h.hN
  filter_upwards [p.smooth, p.zero] with m hs h0 F hF
  exact ContDiffAt.comp (g := F) (0 : ℝ) (by rw [h0]; exact hF) hs

omit h in
theorem FPath.tc {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} (p : YMFlow.Lib.Critical.FPath hL θ M γ u) :
    ∀ᶠ m in atTop, ∀ F : Field (Torus (L m)) (Lie N) → ℝ, ContDiffAt ℝ 2 F 0 → ∀ n ≤ 2,
      taylorCoeff n (fun s => F (γ m s)) = YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT F) (YMFlow.Lib.Critical.crdJ (γ m)) n := by
  filter_upwards [p.smooth, p.zero] with m hs h0 F hF n hn
  exact YMFlow.Lib.Critical.tc_ins hF hs h0 hn

/-- The limit of the coefficients of `𝒩`. -/
def NZJ (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) : ℕ → GLab N → FLab N → ℝ :=
  indR (fun φ => InCoarseZ b φ.1) (YMFlow.Lib.Critical.cv (fun n φ τ => YMFlow.Lib.Critical.insJ (fun n ℓ => iZ G n ℓ φ τ) u n)
    fun n τ i => YMFlow.Lib.Critical.insJ (fun n ℓ => kZ G n ℓ τ i) u n)

/-- The limit of the coefficients of `𝒟(0)` and of its derivatives. -/
def DZJ {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (u : ℕ → FLab N → ℝ) : ℕ → FLab N → GLab N → ℝ :=
  fun n j φ => YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT (KD sel j φ)) u n

/-- The limit of the coefficients of `Π_𝔨`. -/
def PZJ (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) : ℕ → FLab N → FLab N → ℝ :=
  fun n i j => oneK n i j - YMFlow.Lib.Critical.cv (DZJ sel0 u) (NZJ b G u) n i j

theorem GSeq.NJ_eq (p : YMFlow.Lib.Critical.FPath h.hL θ M γ u) : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ φ i, TJ (NF b G L) γ m n φ i =
    indR (fun φ => InCoarseT b φ.1) (YMFlow.Lib.Critical.cv (fun n φ τ => YMFlow.Lib.Critical.insJ (fun n ℓ => iC G L m n ℓ φ τ) (YMFlow.Lib.Critical.crdJ (γ m)) n)
      fun n τ i => YMFlow.Lib.Critical.insJ (fun n ℓ => kC G L m n ℓ τ i) (YMFlow.Lib.Critical.crdJ (γ m)) n) n φ i := by
  filter_upwards [(FPath.tc (p := p)), (FPath.comp_smooth (p := p)) h] with m ht hs n hn φ i
  haveI := h.ok.finite h.hL m
  unfold TJ indR
  simp only [NF_eq]
  split_ifs with hφ
  · exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n
  · have hi : ∀ τ, ContDiffAt ℝ 2 (fun B => (G.onT (L m)).inv (expField B) φ τ) 0 := fun τ =>
      ((h.smooth m).2 φ τ).of_le YMFlow.Lib.Critical.two_le_inf
    have hk : ∀ τ i, ContDiffAt ℝ 2 (fun B => (G.onT (L m)).k (expField B) τ i) 0 := fun τ i =>
      ((h.smooth m).1 τ i).of_le YMFlow.Lib.Critical.two_le_inf
    have hi' : ∀ φ τ, ContDiffAt ℝ 2 (fun B => (G.onT (L m)).inv (expField B) φ τ) 0 := fun φ τ =>
      ((h.smooth m).2 φ τ).of_le YMFlow.Lib.Critical.two_le_inf
    rw [YMFlow.Lib.Critical.tc_cv (f := fun φ (τ : {τ : TT (L m) // (G.tgT (L m)).comp τ}) s => (G.onT (L m)).inv (expField (γ m s)) φ τ.1)
      (g := fun (τ : {τ : TT (L m) // (G.tgT (L m)).comp τ}) i s => (G.onT (L m)).k (expField (γ m s)) τ.1 i)
      (fun φ τ => hs _ (hi' φ τ.1)) (fun τ i => hs _ (hk τ.1 i)) hn]
    unfold YMFlow.Lib.Critical.cv
    refine tsum_congr fun τ => Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    beta_reduce
    rw [ht _ (hi τ.1) _ (by omega), ht _ (hk τ.1 i) _ (by omega)]
    rfl

/-- **The coefficients of `𝒩` along a path.** -/
theorem GSeq.NJ (p : YMFlow.Lib.Critical.FPath h.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (4 * M + 5) * θ ≤ a) (hc : 3 * a ≤ c) :
    YMFlow.Lib.Critical.Dec (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) a θ (4 * M + 5) (TJ (NF b G L) γ) ∧
      YMFlow.Lib.Critical.Cvg (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) (TJ (NF b G L) γ) (NZJ b G u) := by
  have ha1 : (M + 1) * θ ≤ a := by nlinarith
  have ha0 : 0 ≤ a := by nlinarith
  have hi := h.iJ_Dec hθ hM ha1 ha0 hc p.dec
  have hk := h.kJ_Dec hθ hM ha1 ha0 hc p.dec
  have ci := h.iJ_Cvg hθ hM ha1 ha0 hc p.dec p.cvg
  have ck := h.kJ_Cvg hθ hM ha1 ha0 hc p.dec p.cvg
  have h2 : 0 ≤ 2 * (M + 1) := by positivity
  have h3 : (2 * (M + 1) + 2 * (M + 1) + 1) * θ ≤ a := by linarith
  have e : 2 * (M + 1) + 2 * (M + 1) + 1 = 4 * M + 5 := by ring
  have hd := (Dec.indR (h := (Dec.cv (h := hi)) hk hθ h2 h2 h3)) fun m φ => InCoarseT b φ.1
  rw [e] at hd
  exact ⟨hd.congr (h.NJ_eq p), ((Cvg.indR (h := YMFlow.Lib.Critical.Cvg.cv hi hk ci ck hθ h2 h2 h3)) (fun m φ => InCoarseT b φ.1)
    fun m φ => YMFlow.Lib.Critical.inCoarseT_proj (h.ok.2.2.1 m) φ.1).congr (h.NJ_eq p)⟩

/-- The coefficients of `𝒟(0)` and its derivatives along a path. -/
theorem GSeq.DJ {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (p : YMFlow.Lib.Critical.FPath h.hL θ M γ u) (hθ : 0 < θ)
    (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N h.hL) (gSys N h.hL) a θ (2 * (M + 1)) (TJ (fun _ j φ => KD sel j φ) γ) ∧
      YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N h.hL) (gSys N h.hL) (TJ (fun _ j φ => KD sel j φ) γ) (DZJ sel u) := by
  have e : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ (j : FLabT (L m) N) (φ : GLabT (L m) N),
      TJ (fun _ j φ => KD sel j φ) γ m n j φ = YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT (KD sel j φ)) (YMFlow.Lib.Critical.crdJ (γ m)) n := by
    filter_upwards [(FPath.tc (p := p))] with m ht n hn j φ
    exact ht _ (KD_smooth sel j φ 2) n hn
  exact ⟨(DJ_Dec h.hL sel hθ hM ha ha0 p.dec).congr e, (DJ_Cvg h.hL sel hθ hM ha ha0 p.dec p.cvg).congr e⟩

/-- **The coefficients of `Π_𝔨` along a path.** -/
theorem GSeq.PiJ (p : YMFlow.Lib.Critical.FPath h.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (6 * M + 8) * θ ≤ a) (hc : 3 * a ≤ c) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) a θ (6 * M + 8) (TJ (PF b G L) γ) ∧
      YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) (TJ (PF b G L) γ) (PZJ b G u) := by
  have ha1 : (M + 1) * θ ≤ a := by nlinarith
  have ha2 : (4 * M + 5) * θ ≤ a := by nlinarith
  have ha0 : 0 ≤ a := by nlinarith
  obtain ⟨hN, cN⟩ := h.NJ p hθ hM ha2 hc
  obtain ⟨hD, cD⟩ := h.DJ sel0 p hθ hM ha1 ha0
  have h2 : 0 ≤ 2 * (M + 1) := by positivity
  have h4 : 0 ≤ 4 * M + 5 := by positivity
  have h3 : (2 * (M + 1) + (4 * M + 5) + 1) * θ ≤ a := by linarith
  have e : 2 * (M + 1) + (4 * M + 5) + 1 = 6 * M + 8 := by ring
  have hd := (Dec.cv (h := hD)) hN hθ h2 h4 h3
  rw [e] at hd
  have hcv := YMFlow.Lib.Critical.Cvg.cv hD hN cD cN hθ h2 h4 h3
  have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i j, TJ (PF b G L) γ m n i j =
      oneK n i j - YMFlow.Lib.Critical.cv (TJ (fun _ j φ => KD sel0 j φ) γ m) (TJ (NF b G L) γ m) n i j := by
    filter_upwards [(FPath.comp_smooth (p := p)) h] with m hs n hn i j
    unfold TJ
    simp only [PF_eq]
    have h1 : ContDiffAt ℝ 2 (fun s => ∑' φ : GLabT (L m) N, KD sel0 i φ (γ m s) * NF b G L m φ j (γ m s)) 0 :=
      contDiffAt_tsum_fin fun φ => (hs _ (KD_smooth sel0 i φ 2)).mul (hs _ (h.NF_smooth m φ j))
    have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    rw [← YMFlow.Lib.Critical.tc_cv (f := fun i φ s => KD sel0 i φ (γ m s)) (g := fun φ j s => NF b G L m φ j (γ m s))
      (fun i φ => hs _ (KD_smooth sel0 i φ 2)) (fun φ j => hs _ (h.NF_smooth m φ j)) hn]
    unfold taylorCoeff
    rw [iteratedDeriv_fun_sub contDiffAt_const (h1.of_le hn'), iteratedDeriv_const, sub_div]
    congr 1
    unfold oneK
    by_cases h0 : n = 0 <;> by_cases h5 : i = j <;> simp [h0, h5]
  have hM8 : 0 ≤ 6 * M + 8 := by positivity
  exact ⟨((Dec.sub (h := oneK_Dec hM8 hθ.le)) hd).congr he, ((Cvg.sub (h := oneK_Cvg)) hcv).congr he⟩

end Gauge

end YMFlow.M3.Proofs.FieldEnergyS
