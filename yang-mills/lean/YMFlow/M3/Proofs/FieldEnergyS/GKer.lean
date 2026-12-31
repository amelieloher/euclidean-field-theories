module

public import YMFlow.M3.Proofs.FieldEnergyS.SysG
public import YMFlow.M3.Proofs.FieldEnergyS.Ins
public import YMFlow.Lib.Laplace.RQ12

/-!
# l.fieldenergy, Part B: the kernels of a gauge condition along a path (B:67-69)

`ins_Dec`, `ins_Cvg`: the insertion of a slowly growing path into a family of kernels whose derivatives decay from the
row label is a family of decaying kernels, and converges with its data. `GSeq`: a gauge condition on a sequence of tori
whose sides tend to infinity. `kJ_Dec`, `kJ_Cvg`, `iJ_Dec`, `iJ_Cvg`: the kernels of `𝔨_U` and of `(𝔨_U𝒟_U(0))⁻¹` at
`U = exp(γ(s))`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L L' : ℕ → ℕ+}

/-! ## The diameter of the labels -/

theorem ldist_le_tupleDiam {R : Type} [CommRing R] [CoordAbs R] {l : ℕ} (es : Fin l → Link R) (r r' : Fin l) :
    ldist (es r) (es r') ≤ tupleDiam es :=
  Finset.le_sup (f := fun st : Fin l × Fin l => ldist (es st.1) (es st.2)) (Finset.mem_univ (r, r'))

theorem exp_tupleDiam_le {R : Type} [CommRing R] [CoordAbs R] {a c : ℝ} (ha : 0 ≤ a) (hc : 3 * a ≤ c) (e e' : Link R)
    {n : ℕ} (hn : n ≤ 2) (es : Fin n → Link R) :
    Real.exp (-(c * (tupleDiam (Matrix.vecCons e (Matrix.vecCons e' es)) : ℝ))) ≤
      Real.exp (-(a * (pdist e.1 e'.1 : ℝ))) * Real.exp (-(a * ∑ r, (pdist e.1 (es r).1 : ℝ))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  set v : Fin (n + 2) → Link R := Matrix.vecCons e (Matrix.vecCons e' es)
  have h1 : (pdist e.1 e'.1 : ℝ) ≤ tupleDiam v := by exact_mod_cast ldist_le_tupleDiam v 0 1
  have h2 : ∀ r, (pdist e.1 (es r).1 : ℝ) ≤ tupleDiam v := fun r => by
    exact_mod_cast ldist_le_tupleDiam v 0 r.succ.succ
  have h3 : ∑ r, (pdist e.1 (es r).1 : ℝ) ≤ n * (tupleDiam v : ℝ) := by
    calc _ ≤ ∑ _r : Fin n, (tupleDiam v : ℝ) := Finset.sum_le_sum fun r _ => h2 r
      _ = _ := by simp
  have h0 : (0 : ℝ) ≤ tupleDiam v := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h4 : (n : ℝ) * (tupleDiam v : ℝ) ≤ 2 * tupleDiam v := mul_le_mul_of_nonneg_right hn' h0
  have h5 : a * ((pdist e.1 e'.1 : ℝ) + ∑ r, (pdist e.1 (es r).1 : ℝ)) ≤ a * (3 * tupleDiam v) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h6 : 3 * a * (tupleDiam v : ℝ) ≤ c * tupleDiam v := mul_le_mul_of_nonneg_right hc h0
  linarith

/-! ## A gauge condition on a sequence of tori -/

section Gauge

variable {T : Type} {TT : ℕ+ → Type}

/-- A gauge condition with its constants on a sequence of tori whose sides tend to infinity. -/
structure GSeq (b : ℕ) (G : GaugeCond N T TT) (L : ℕ → ℕ+) (δ c : ℝ) (C : ℕ → ℝ) : Prop where
  hN : 1 ≤ N
  hL : Tendsto (fun m => (L m : ℕ)) atTop atTop
  δ0 : 0 < δ
  c0 : 0 < c
  ok : TgOK b G L
  onZ : IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ
  onT : ∀ m, IsGaugeCondOn (InCoarseT b (L := L m)) (G.tgT (L m)) δ c C (G.onT (L m))
  conv : G.Converges b δ

variable {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

theorem flat_small_T (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) {R : Type} [CommRing R] (p : Plaq R) :
    absSU (hol (1 : Field R (SU N)) p) ≤ δ := by
  have : hol (1 : Field R (SU N)) p = 1 := by simp [hol]
  rw [this, YMFlow.Lib.Critical.absSU_one hN]
  exact hδ

/-- The derivatives of `𝔨_U` at the flat field. -/
def kC (G : GaugeCond N T TT) (L : ℕ → ℕ+) (m : ℕ) (n : ℕ) (ℓ : Fin n → FLabT (L m) N)
    (τ : {τ : TT (L m) // (G.tgT (L m)).comp τ}) (i : FLabT (L m) N) : ℝ :=
  YMFlow.Lib.Critical.cfT (fun B => (G.onT (L m)).k (expField B) τ.1 i) n ℓ

/-- The derivatives of `(𝔨_U𝒟_U(0))⁻¹` at the flat field. -/
def iC (G : GaugeCond N T TT) (L : ℕ → ℕ+) (m : ℕ) (n : ℕ) (ℓ : Fin n → FLabT (L m) N)
    (φ : GLabT (L m) N) (τ : {τ : TT (L m) // (G.tgT (L m)).comp τ}) : ℝ :=
  YMFlow.Lib.Critical.cfT (fun B => (G.onT (L m)).inv (expField B) φ τ.1) n ℓ

/-- The same on `ℤ⁴`. -/
def kZ (G : GaugeCond N T TT) (n : ℕ) (ℓ : Fin n → FLab N) (τ : {τ : T // G.tgZ.comp τ}) (i : FLab N) : ℝ :=
  YMFlow.Lib.Critical.cfT (fun B => G.onZ.k (expField B) τ.1 i) n ℓ

/-- The same on `ℤ⁴`. -/
def iZ (G : GaugeCond N T TT) (n : ℕ) (ℓ : Fin n → FLab N) (φ : GLab N) (τ : {τ : T // G.tgZ.comp τ}) : ℝ :=
  YMFlow.Lib.Critical.cfT (fun B => G.onZ.inv (expField B) φ τ.1) n ℓ

variable (h : GSeq b G L δ c C)
include h

theorem GSeq.expMul_eq (m : ℕ) (f : Field (Torus (L m)) (SU N) → ℝ) :
    (fun B : Field (Torus (L m)) (Lie N) => f (expField B)) = fun B => f (expMul B 1) := by
  have := h.hN
  funext B; rw [YMFlow.Lib.Critical.expMul_one]

theorem GSeq.kC_bound {a : ℝ} (ha : 0 ≤ a) (hc : 3 * a ≤ c) (m : ℕ) (τ i) :
    YMFlow.Lib.Critical.CfB (fun n ℓ => kC G L m n ℓ τ i) (YMFlow.Lib.Critical.dT (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) m τ) a
      (YMFlow.Lib.Critical.C3 C * Real.exp (-(a * YMFlow.Lib.Critical.dT (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) m τ i))) := by
  intro n hn ℓ
  have hb := ((h.onT m) 1 (flat_small_T h.hN h.δ0.le)).2.2.2.2.2.2.2.2.1 n (fun r => (ℓ r).1) (fun r => (ℓ r).2) τ.1 i
  have h1 : |kC G L m n ℓ τ i| ≤ C n * Real.exp (-(c * (tupleDiam (Matrix.vecCons ((G.tgT (L m)).site τ.1, (0 : Dir))
      (Matrix.vecCons i.1 fun r => (ℓ r).1)) : ℝ))) := by
    unfold kC YMFlow.Lib.Critical.cfT
    rw [h.expMul_eq m fun U => (G.onT (L m)).k U τ.1 i]
    convert hb using 2
    congr
  refine h1.trans ?_
  have h2 := exp_tupleDiam_le ha hc ((G.tgT (L m)).site τ.1, (0 : Dir)) i.1 hn fun r => (ℓ r).1
  refine (mul_le_mul (YMFlow.Lib.Critical.le_C3 C hn) h2 (Real.exp_pos _).le (YMFlow.Lib.Critical.C3_nonneg C)).trans (le_of_eq ?_)
  rw [mul_assoc]; rfl

theorem GSeq.iC_bound {a : ℝ} (ha : 0 ≤ a) (hc : 3 * a ≤ c) (m : ℕ) (φ τ) :
    YMFlow.Lib.Critical.CfB (fun n ℓ => iC G L m n ℓ φ τ) (YMFlow.Lib.Critical.dT (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) m φ) a
      (YMFlow.Lib.Critical.C3 C * Real.exp (-(a * YMFlow.Lib.Critical.dT (gSys N h.hL) (tSys h.hL h.ok) m φ τ))) := by
  intro n hn ℓ
  have hb := ((h.onT m) 1 (flat_small_T h.hN h.δ0.le)).2.2.2.2.2.2.2.2.2 n (fun r => (ℓ r).1) (fun r => (ℓ r).2) φ τ.1
  have h1 : |iC G L m n ℓ φ τ| ≤ C n * Real.exp (-(c * (tupleDiam (Matrix.vecCons (φ.1, (0 : Dir))
      (Matrix.vecCons ((G.tgT (L m)).site τ.1, (0 : Dir)) fun r => (ℓ r).1)) : ℝ))) := by
    unfold iC YMFlow.Lib.Critical.cfT
    rw [h.expMul_eq m fun U => (G.onT (L m)).inv U φ τ.1]
    convert hb using 2
    congr
  refine h1.trans ?_
  have h2 := exp_tupleDiam_le ha hc (φ.1, (0 : Dir)) ((G.tgT (L m)).site τ.1, (0 : Dir)) hn fun r => (ℓ r).1
  refine (mul_le_mul (YMFlow.Lib.Critical.le_C3 C hn) h2 (Real.exp_pos _).le (YMFlow.Lib.Critical.C3_nonneg C)).trans (le_of_eq ?_)
  rw [mul_assoc]; rfl

theorem GSeq.conv_aux (n : ℕ) (ℓ : Fin n → FLab N) (τ : T) :
    (∀ i : FLab N, Tendsto (fun m => YMFlow.Lib.Critical.cfT (fun B => (G.onT (L m)).k (expField B) (G.tproj (L m) τ)
        (projLink (L m) i.1, i.2)) n fun r => (projLink (L m) (ℓ r).1, (ℓ r).2)) atTop
      (𝓝 (YMFlow.Lib.Critical.cfT (fun B => G.onZ.k (expField B) τ i) n ℓ))) ∧
    ∀ φ : GLab N, Tendsto (fun m => YMFlow.Lib.Critical.cfT (fun B => (G.onT (L m)).inv (expField B) (proj (L m) φ.1, φ.2)
        (G.tproj (L m) τ)) n fun r => (projLink (L m) (ℓ r).1, (ℓ r).2)) atTop
      (𝓝 (YMFlow.Lib.Critical.cfT (fun B => G.onZ.inv (expField B) φ τ) n ℓ)) := by
  have hc := h.conv 1 L (fun _ => 1) (fun p => flat_small_T h.hN h.δ0.le p) h.ok.2.2.1
    (fun m p => flat_small_T h.hN h.δ0.le p) h.hL (fun e => tendsto_const_nhds) n (fun r => (ℓ r).1)
    (fun r => (ℓ r).2) τ
  have e1 : ∀ (R : Type) [CommRing R] (f : Field R (SU N) → ℝ),
      (fun B : Field R (Lie N) => f (expField B)) = fun B => f (expMul B 1) := fun R _ f => by
    funext B; rw [YMFlow.Lib.Critical.expMul_one]
  unfold YMFlow.Lib.Critical.cfT
  refine ⟨fun i => ?_, fun φ => ?_⟩
  · have h1 := hc.1 i
    rw [e1 ℤ fun U => G.onZ.k U τ i]
    convert h1 using 3
    all_goals exact funext fun B => by rw [YMFlow.Lib.Critical.expMul_one]
  · have h1 := hc.2 φ
    rw [e1 ℤ fun U => G.onZ.inv U φ τ]
    convert h1 using 3
    all_goals exact funext fun B => by rw [YMFlow.Lib.Critical.expMul_one]

/-- The smoothness of the kernels in the field. -/
theorem GSeq.smooth (m : ℕ) :
    (∀ τ i, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B => (G.onT (L m)).k (expField B) τ i) 0) ∧
      ∀ φ τ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B => (G.onT (L m)).inv (expField B) φ τ) 0 := by
  have h1 := fun p => flat_small_T (R := Torus (L m)) h.hN h.δ0.le p
  refine ⟨fun τ i => ?_, fun φ τ => ?_⟩
  · rw [h.expMul_eq m fun U => (G.onT (L m)).k U τ i]
    exact YMFlow.Lib.Laplace.contDiffAt_of_smoothSlices fun j => slice_k (h.onT m) h1 τ i j
  · rw [h.expMul_eq m fun U => (G.onT (L m)).inv U φ τ]
    exact YMFlow.Lib.Laplace.contDiffAt_of_smoothSlices fun j => slice_inv (h.onT m) h1 φ τ j

variable {a θ M : ℝ} {v : ∀ m, ℕ → FLabT (L m) N → ℝ} {u : ℕ → FLab N → ℝ}

theorem GSeq.kJ_Dec (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hc : 3 * a ≤ c)
    (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N h.hL) θ M v) :
    YMFlow.Lib.Critical.Dec (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) a θ (2 * (M + 1)) fun m n τ i => YMFlow.Lib.Critical.insJ (fun n ℓ => kC G L m n ℓ τ i) (v m) n :=
  YMFlow.Lib.Critical.ins_Dec _ _ (YMFlow.Lib.Critical.fSys N h.hL) hθ hM ha (YMFlow.Lib.Critical.dT (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL))
    (fun _ _ _ => Nat.cast_nonneg _) (fun m => YMFlow.Lib.Critical.nT_le_add (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) m) (YMFlow.Lib.Critical.C3_nonneg C)
    (Eventually.of_forall fun m => h.kC_bound ha0 hc m) hv

theorem GSeq.iJ_Dec (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hc : 3 * a ≤ c)
    (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N h.hL) θ M v) :
    YMFlow.Lib.Critical.Dec (gSys N h.hL) (tSys h.hL h.ok) a θ (2 * (M + 1)) fun m n φ τ => YMFlow.Lib.Critical.insJ (fun n ℓ => iC G L m n ℓ φ τ) (v m) n :=
  YMFlow.Lib.Critical.ins_Dec _ _ (YMFlow.Lib.Critical.fSys N h.hL) hθ hM ha (YMFlow.Lib.Critical.dT (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL))
    (fun _ _ _ => Nat.cast_nonneg _) (fun m => YMFlow.Lib.Critical.nT_le_add (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) m) (YMFlow.Lib.Critical.C3_nonneg C)
    (Eventually.of_forall fun m => h.iC_bound ha0 hc m) hv

theorem GSeq.kJ_Cvg (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hc : 3 * a ≤ c)
    (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N h.hL) θ M v) (cv : YMFlow.Lib.Critical.UCvg (YMFlow.Lib.Critical.fSys N h.hL) v u) :
    YMFlow.Lib.Critical.Cvg (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) (fun m n τ i => YMFlow.Lib.Critical.insJ (fun n ℓ => kC G L m n ℓ τ i) (v m) n)
      fun n τ i => YMFlow.Lib.Critical.insJ (fun n ℓ => kZ G n ℓ τ i) u n :=
  YMFlow.Lib.Critical.ins_Cvg _ _ (YMFlow.Lib.Critical.fSys N h.hL) ha0 hθ hM ha (YMFlow.Lib.Critical.dT (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL))
    (fun _ _ _ => Nat.cast_nonneg _) (fun m => YMFlow.Lib.Critical.nT_le_add (tSys h.hL h.ok) (YMFlow.Lib.Critical.fSys N h.hL) m) (YMFlow.Lib.Critical.C3_nonneg C)
    (Eventually.of_forall fun m => h.kC_bound ha0 hc m) hv cv fun n _ ℓ τ i => (h.conv_aux n ℓ τ.1).1 i

theorem GSeq.iJ_Cvg (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (ha0 : 0 ≤ a) (hc : 3 * a ≤ c)
    (hv : YMFlow.Lib.Critical.UDec (YMFlow.Lib.Critical.fSys N h.hL) θ M v) (cv : YMFlow.Lib.Critical.UCvg (YMFlow.Lib.Critical.fSys N h.hL) v u) :
    YMFlow.Lib.Critical.Cvg (gSys N h.hL) (tSys h.hL h.ok) (fun m n φ τ => YMFlow.Lib.Critical.insJ (fun n ℓ => iC G L m n ℓ φ τ) (v m) n)
      fun n φ τ => YMFlow.Lib.Critical.insJ (fun n ℓ => iZ G n ℓ φ τ) u n :=
  YMFlow.Lib.Critical.ins_Cvg _ _ (YMFlow.Lib.Critical.fSys N h.hL) ha0 hθ hM ha (YMFlow.Lib.Critical.dT (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL))
    (fun _ _ _ => Nat.cast_nonneg _) (fun m => YMFlow.Lib.Critical.nT_le_add (gSys N h.hL) (YMFlow.Lib.Critical.fSys N h.hL) m) (YMFlow.Lib.Critical.C3_nonneg C)
    (Eventually.of_forall fun m => h.iC_bound ha0 hc m) hv cv fun n _ ℓ φ τ => (h.conv_aux n ℓ τ.1).2 φ

end Gauge

end YMFlow.M3.Proofs.FieldEnergyS
