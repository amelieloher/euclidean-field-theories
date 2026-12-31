module

public import YMFlow.M3.Proofs.Retained.SeqT
public import YMFlow.M3.Proofs.Retained.EnO
public import YMFlow.M3.Proofs.Retained.LimP
public import YMFlow.M3.Proofs.Retained.LimE

/-!
# x.retained, stage S2: the limits along the coarse lines

`cZ`, `YY`, `ZZ`: the limits of the propagators and of the vectors of the tori; they depend neither on the sequence nor on the line.
`line_raw`: their equations. `raw_seq`, `rawO_seq`: their energies, from x.reproduction.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.Graphs (CV)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε : ℝ}

/-- The limit of the propagators. -/
def cZ (K : Construction N ε) (X : Lie N) (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : JLab N → JLab N → T3 :=
  kC K CZ fun ℓ => crd (magA1 X) ℓ

/-- The limits of the first-order vectors. -/
def YY {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c Cj)
    (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (a : FLab N) : JLab N → T3 := yZ (cZ K X CZ) (V2Z K X W0) a

/-- The limits of the second-order vectors. -/
def ZZ {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c Cj)
    (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (a b : FLab N) : JLab N → T3 :=
  zZ (cZ K X CZ) (V3Z K X W0) (YY K X W0 CZ a) (YY K X W0 CZ b)

section Coarse

variable {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {X : Lie N} {W0 : LocalAction N c Cj}
  {CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem cZ_mv (w : JLab N → T3) (f : Link ℤ) (α : LieIdx N) : mv (cZ K X CZ) w (.inr f, α) = 0 :=
  (tsum_congr fun b => by rw [show cZ K X CZ (.inr f, α) b = 0 from rfl, zero_mul]).trans tsum_zero

theorem YY_co (a e : FLab N) : YY K X W0 CZ a (YMFlow.M3.Proofs.Retained.cl e) = if e = a then 1 else 0 := by
  show dlZ a (.inr e.1, e.2) + -mv (cZ K X CZ) _ (.inr e.1, e.2) = _
  rw [cZ_mv, neg_zero, add_zero]
  unfold dlZ
  by_cases h : e = a
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun q => h (Prod.ext (Sum.inr_injective (Prod.mk.inj q).1) (Prod.mk.inj q).2)]

theorem ZZ_co (a b : FLab N) (f : Link ℤ) (α : LieIdx N) : ZZ K X W0 CZ a b (.inr f, α) = 0 := by
  show -mv (cZ K X CZ) _ (.inr f, α) = 0
  rw [cZ_mv, neg_zero]

/-- The first derivatives of an action at `U^{(t)}` vanish. -/
theorem act_coarse (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) (is : Fin 1 → FLab N) :
    (tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk is) (bs is)) = 0 := by
  obtain ⟨t₀, ht₀, hI⟩ := hI
  have s : StatEv W0.toLocalTerms X := statEv_of ht₀ fun t ht e Y => (hI X hX t ht).2 _ _ W0 e Y
  have e : (fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk is) (bs is)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [s] with t ht
    rw [act_tr, ← transDerivW_one W0.toLocalTerms X t ht (lk is 0) (matAct (Upsilon X t (midpt (lk is 0)) (ptR (lk is 0).1)) (bs is 0))]
    congr 1 <;> exact funext fun r => by rw [Subsingleton.elim r 0]
  refine T3.ext fun n => ?_
  rw [tT_apply, YMFlow.Lib.Misc.taylorCoeff_congr e, YMFlow.Lib.Taylor.taylorCoeff_zero_fun]
  rfl

theorem w2F_symm {c₁ : ℝ} {Cj₁ : ℕ → ℝ} {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} (j : JB K W0 W1 H X) (a b : JLab N) :
    W2F K W0 W1 H X a b = W2F K W0 W1 H X b a := by
  unfold W2F
  rw [j.loc.ok.W2_symm a b]
  exact if_congr and_comm rfl rfl

/-- The second derivatives of `W₁ - log(J/J(0))` are symmetric. -/
theorem wz2_symm {c₁ : ℝ} {Cj₁ : ℕ → ℝ} {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} (j : JB K W0 W1 H X) (a b : JLab N) :
    wZ2 K X W1 H a b = wZ2 K X W1 H b a := by
  have z : ∀ a b : JLab N, onT K.b a → wZ2 K X W1 H a b = 0 ∧ wZ2 K X W1 H b a = 0 := by
    rintro _ ⟨e' | f', α'⟩ ⟨e, α, rfl, t⟩
    · exact ⟨if_pos (.inl t), if_pos (.inr t)⟩
    · exact ⟨rfl, rfl⟩
  by_cases ha : onT K.b a
  · rw [(z a b ha).1, (z a b ha).2]
  by_cases hb : onT K.b b
  · rw [(z b a hb).1, (z b a hb).2]
  rw [← wz2_rot (W0 := W0) ha hb, ← wz2_rot (W0 := W0) hb ha, ← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp,
    ← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  refine congrArg₂ (· * ·) (mul_comm _ _) (w2F_symm j _ _)

end Coarse

/-! ## One line -/

section Line

variable {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {H : HaarChart N} {r r' ρ : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ} {X : Lie N}
  {F : ∀ m, Fin 4 → Field (Torus (Lc m)) (SU N) → ℝ}
  (h : CSeq K (W 0) r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (D : ∀ m, TD H K W ρ (Lc m) (UT m) (F m)) (O : LgOk N ρ) (hX : ‖X‖ = 1)
  (hu : ulim UZ (fun ℓ => crd (magA1 X) ℓ) = uA (aT K.b X)) {A : ∀ m, Field (Torus (Lc m)) (Lie N)}
  (hA : ∀ θ, 0 < θ → CLine h.hL θ A fun ℓ => crd (magA1 X) ℓ)

theorem l_cc (m : ℕ) : ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) ((D m).cc (s • A m)) = gam K UT A m s := cc_gam m (D m).gB A

include h D O hX hu hA

theorem l_V {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) :
    VL (jSys K h.hL) (fun m (is : Fin d → JT K (Lc m)) => VT K (W 0) (D m).cc (A m) is) (phF K X (W 0)) := VT_tr h H O hX (l_cc D) hA hu hd hd0

omit hX hu in
theorem l_C : KerL (jSys K h.hL) (fun m => CJt K (W 0) (D m).cc (A m)) (cZ K X CZ) := CJt_ker h H O (l_cc D) hA

theorem l_V2 : KerL (jSys K h.hL) (fun m => V2t K (W 0) (D m).cc (A m)) (V2Z K X (W 0)) := V2_ker (l_V h D O hX hu hA (by norm_num) two_pos)

theorem l_V3 : V3L (jSys K h.hL) (fun m => V3t K (W 0) (D m).cc (A m)) (V3Z K X (W 0)) := V3_v3 (l_V h D O hX hu hA (by norm_num) three_pos)

theorem l_V4 : V4L (jSys K h.hL) (fun m => V4t K (W 0) (D m).cc (A m)) (V4Z K X (W 0)) := V4_v4 (l_V h D O hX hu hA (by norm_num) four_pos)

theorem l_y (a : FLab N) : VecL (jSys K h.hL) (fun m => yJ K (D m).cc (A m) (bT Lc a m)) (YY K X (W 0) CZ a) :=
  y_vec (fun m => (D m).T) A (l_C h D O hA) (l_V2 h D O hX hu hA) a

theorem l_z (a b : FLab N) : VecL (jSys K h.hL) (fun m => zJ K (D m).cc (A m) (bT Lc a m) (bT Lc b m)) (ZZ K X (W 0) CZ a b) :=
  z_vec (fun m => (D m).T) A (l_C h D O hA) (l_V3 h D O hX hu hA) (l_y h D O hX hu hA a) (l_y h D O hX hu hA b)

/-- **The propagator.** -/
theorem l_prop {W1 : LocalAction N c Cj} (j : JB K (W 0) W1 H X) [Nontrivial (CV N)] {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (h0 : IsTreeInv0 K (W 0) X G0) : cZ K X CZ = rm K X (tT0 h0) := by
  have hC := l_C h D O hA
  exact prop_eq j h0 (fun a => (hC.row a).vd) (fun a ha b => C_l hC ha b) (fun a b hb => C_r hC a hb)
    fun a b ha hb => inv_lim (fun m => (D m).T) hC (l_V2 h D O hX hu hA) ha hb

/-- The cubic energy. -/
theorem l_n3 (a : Fin 3 → FLab N) : Tendsto (fun m => tT fun s => iteratedFDeriv ℝ 3 (fun B => F m 0 (expMul B (expField (s • A m)))) 0
    fun i => bT Lc (a i) m) atTop (𝓝 (eV (phF K X (W 0)) fun i => YY K X (W 0) CZ (a i))) :=
  lim3 (fun m => (D m).T) A (fun m => (D m).hr) (κ := fun m => F m 0 (expField 0)) (fun m => (D m).f0) (l_V h D O hX hu hA (by norm_num) three_pos)
    (fun a => l_y h D O hX hu hA a) a

/-- The quartic energy. -/
theorem l_n4 (a : Fin 4 → FLab N) : Tendsto (fun m => tT fun s => iteratedFDeriv ℝ 4 (fun B => F m 0 (expMul B (expField (s • A m)))) 0
    fun i => bT Lc (a i) m) atTop (𝓝 ((eV (phF K X (W 0)) fun i => YY K X (W 0) CZ (a i)) +
      eV (phF K X (W 0)) ![ZZ K X (W 0) CZ (a 0) (a 1), YY K X (W 0) CZ (a 2), YY K X (W 0) CZ (a 3)] +
      eV (phF K X (W 0)) ![YY K X (W 0) CZ (a 1), ZZ K X (W 0) CZ (a 0) (a 2), YY K X (W 0) CZ (a 3)] +
      eV (phF K X (W 0)) ![YY K X (W 0) CZ (a 0), ZZ K X (W 0) CZ (a 1) (a 2), YY K X (W 0) CZ (a 3)])) :=
  lim4 (fun m => (D m).T) A (fun m => (D m).hr) (κ := fun m => F m 0 (expField 0)) (fun m => (D m).f0) (l_V h D O hX hu hA (by norm_num) three_pos)
    (fun a => l_y h D O hX hu hA a) (l_V h D O hX hu hA (by norm_num) four_pos) (fun a b => l_z h D O hX hu hA a b) a

/-- The first one-loop energy. -/
theorem l_o1 (hI : M2.Image.Stmt N ε K) (a : FLab N) : Tendsto (fun m => tT fun s => fderiv ℝ (fun B => F m 1 (expMul B (expField (s • A m)))) 0
    (bT Lc a m)) atTop (𝓝 ((1 / 2 : ℝ) • tr (mm (cZ K X CZ) (cx (YY K X (W 0) CZ a) (V3Z K X (W 0)))))) :=
  lim_o1 (fun m => (D m).T) A (fun m => (D m).zO) (fun m => (D m).hr) (κ := fun m => F m 1 (expField 0)) (fun m => (D m).f1) (l_C h D O hA)
    (l_V3 h D O hX hu hA) (w1_lim h H O hX hI (l_cc D) hA hu) (fun a => l_y h D O hX hu hA a) a

/-- The second one-loop energy. -/
theorem l_o2 (hI : M2.Image.Stmt N ε K) (a b : FLab N) :
    Tendsto (fun m => tT fun s => D2 (fun B => F m 1 (expMul B (expField (s • A m)))) 0 (bT Lc a m) (bT Lc b m)) atTop
      (𝓝 (pr (mv (fun b a => wZ2 K X (W 1) H a b) (YY K X (W 0) CZ a)) (YY K X (W 0) CZ b) +
        (1 / 2 : ℝ) • (tr (mm (cZ K X CZ) (cx (ox (YY K X (W 0) CZ a) (YY K X (W 0) CZ b)) fun p => V4Z K X (W 0) p.1 p.2)) -
          tr (mm (mm (mm (cZ K X CZ) (cx (YY K X (W 0) CZ a) (V3Z K X (W 0)))) (cZ K X CZ)) (cx (YY K X (W 0) CZ b) (V3Z K X (W 0)))) +
          tr (mm (cZ K X CZ) (cx (ZZ K X (W 0) CZ a b) (V3Z K X (W 0))))))) :=
  lim_o2 (fun m => (D m).T) A (fun m => (D m).zO) (fun m => (D m).hr) (κ := fun m => F m 1 (expField 0)) (fun m => (D m).f1) (l_C h D O hA)
    (l_V3 h D O hX hu hA) (w1_lim h H O hX hI (l_cc D) hA hu) (fun a => l_y h D O hX hu hA a) (l_V4 h D O hX hu hA) (w2_lim h H O hX (l_cc D) hA hu)
    (fun a b => l_z h D O hX hu hA a b) a b

end Line

/-! ## The energies of the limits -/

section Seq

variable {K : Construction N ε} {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {W : Fin 3 → LocalAction N Fd.c Fd.Cj}
  (hW : W = fun h : Fin 3 => Fd.Winf ⟨h, h.2.trans_le (Nat.succ_le_succ hq)⟩) {r r' ρ : ℝ}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (side m)) (SU N) → Field (Torus (fS K side m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ} {X : Lie N}
  {F : ∀ m, Fin 4 → Field (Torus (side m)) (SU N) → ℝ} (hR : Reproduction.Stmt N ε K) (H : HaarChart N) (hX : ‖X‖ = 1)
  (hF : ∀ m, IsLaplaceCoeffs K W (side m) (F m))

include hq hW hR H hX hF

theorem jets0 {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 6) (is : Fin k → FLab N) : Tendsto (fun m => dirDeriv (fun B => F m 0 (expField B) -
    ((W 0).toLocalTerms.onTorus (expField B) + 0 * (W 0).toLocalTerms.onTorus (expField B))) 0 (fun r => projLink (side m) (is r).1)
      fun r => lieBasis N (is r).2) atTop (𝓝 0) := by
  subst hW
  have h := rep_jets hR H hq Fd hX side_lim hF 0 h1 (by simpa using hk) is
  rw [if_pos rfl] at h
  exact h

theorem jets1 {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 4) (is : Fin k → FLab N) : Tendsto (fun m => dirDeriv (fun B => F m 1 (expField B) -
    ((W 1).toLocalTerms.onTorus (expField B) + Fd.ainf 1 * (W 0).toLocalTerms.onTorus (expField B))) 0 (fun r => projLink (side m) (is r).1)
      fun r => lieBasis N (is r).2) atTop (𝓝 0) := by
  subst hW
  have h := rep_jets hR H hq Fd hX side_lim hF 1 h1 (by show k + 2 * 1 ≤ 6; omega) is
  rw [if_neg (by decide)] at h
  exact h

/-- Lines for the derivatives of `F₀`. -/
theorem line0 (O : LgOk N ρ) {d : ℕ} (hd : d + 1 ≤ 4) (is : Fin (d + 1) → FLab N) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    ∃ A : ∀ R, Field (Torus (side (φ R))) (Lie N),
      (∀ (hL' : Tendsto (fun R => (side (φ R) : ℕ)) atTop atTop) (θ : ℝ), 0 < θ → CLine hL' θ A fun ℓ => crd (magA1 X) ℓ) ∧
      Tendsto (fun R => tT fun s : ℝ => iteratedFDeriv ℝ (d + 1) (fun B => F (φ R) 0 (expMul B (expField (s • A R)))) 0
        fun r => bT (side ∘ φ) (is r) R) atTop (𝓝 (tT fun t => actionDerivZ (W 0).toLocalTerms (magField X t) (lk is) (bs is))) := by
  have h := lhs_lim (W 0).toLocalTerms (W 0).toLocalTerms 0 hX O side_lim (F := fun m => F m 0) (fun m => (hF m).1 0) (d := d) (by omega)
    (fun k h1 hk is => jets0 hq Fd hW hR H hX hF h1 (by omega) is) is
  simpa only [zero_smul, add_zero] using h

/-- Lines for the derivatives of `F₁`. -/
theorem line1' (O : LgOk N ρ) {d : ℕ} (hd : d + 1 ≤ 2) (is : Fin (d + 1) → FLab N) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    ∃ A : ∀ R, Field (Torus (side (φ R))) (Lie N),
      (∀ (hL' : Tendsto (fun R => (side (φ R) : ℕ)) atTop atTop) (θ : ℝ), 0 < θ → CLine hL' θ A fun ℓ => crd (magA1 X) ℓ) ∧
      Tendsto (fun R => tT fun s : ℝ => iteratedFDeriv ℝ (d + 1) (fun B => F (φ R) 1 (expMul B (expField (s • A R)))) 0
        fun r => bT (side ∘ φ) (is r) R) atTop (𝓝 ((tT fun t => actionDerivZ (W 1).toLocalTerms (magField X t) (lk is) (bs is)) +
          Fd.ainf 1 • tT fun t => actionDerivZ (W 0).toLocalTerms (magField X t) (lk is) (bs is))) :=
  lhs_lim (W 1).toLocalTerms (W 0).toLocalTerms (Fd.ainf 1) hX O side_lim (F := fun m => F m 1) (fun m => (hF m).1 1) (d := d) (by omega)
    (fun k h1 hk is => jets1 hq Fd hW hR H hX hF h1 (by omega) is) is

variable (h : CSeq K (W 0) r r' side UZ CZ LZ UT c₁ C₁ C₂) (D : ∀ m, TD H K W ρ (side m) (UT m) (F m)) (O : LgOk N ρ)
  (hu : ulim UZ (fun ℓ => crd (magA1 X) ℓ) = uA (aT K.b X))

include h D O hu

/-- **The limits of the vectors with their equations and energies.** -/
theorem raw_seq [Inhabited (FLab N)] : Raw K X (W 0) (YY K X (W 0) CZ) (ZZ K X (W 0) CZ) := by
  obtain ⟨φ, hφ, A, hA, -⟩ := line0 hq Fd hW hR H hX hF O (d := 0) (by norm_num) fun _ => default
  have h' := cseq_comp h hφ
  have hA' := hA h'.hL
  have T := fun m => (D (φ m)).T
  have vy := l_y h' (fun m => D (φ m)) O hX hu hA'
  have vz := l_z h' (fun m => D (φ m)) O hX hu hA'
  have v2 := l_V2 h' (fun m => D (φ m)) O hX hu hA'
  have v3 := l_V3 h' (fun m => D (φ m)) O hX hu hA'
  refine ⟨fun a => (vy a).vd, fun a => lim_zt (vy a), YY_co, fun a e α => lim_s1 T v2 (vy a) e α, fun a b => (vz a b).vd, fun a b => lim_zt (vz a b),
    ZZ_co, fun a b e α => lim_s2 T v2 v3 (vy a) (vy b) (vz a b) e α, fun a => ?_, fun a => ?_⟩
  · obtain ⟨φ, hφ, A, hA, hl⟩ := line0 hq Fd hW hR H hX hF O (d := 2) (by norm_num) a
    have h' := cseq_comp h hφ
    exact tendsto_nhds_unique (l_n3 h' (fun m => D (φ m)) O hX hu (hA h'.hL) a) hl
  · obtain ⟨φ, hφ, A, hA, hl⟩ := line0 hq Fd hW hR H hX hF O (d := 3) (by norm_num) a
    have h' := cseq_comp h hφ
    exact tendsto_nhds_unique (l_n4 h' (fun m => D (φ m)) O hX hu (hA h'.hL) a) hl

/-- **The limit of the propagators.** -/
theorem prop_seq [Inhabited (FLab N)] [Nontrivial (CV N)] (j : JB K (W 0) (W 1) H X) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (h0 : IsTreeInv0 K (W 0) X G0) : cZ K X CZ = rm K X (tT0 h0) := by
  obtain ⟨φ, hφ, A, hA, -⟩ := line0 hq Fd hW hR H hX hF O (d := 0) (by norm_num) fun _ => default
  have h' := cseq_comp h hφ
  exact l_prop h' (fun m => D (φ m)) O hX hu (hA h'.hL) j h0

/-- **The one-loop energies of the limits.** -/
theorem rawO_seq (hI : M2.Image.Stmt N ε K) (j : JB K (W 0) (W 1) H X) :
    RawO K X (W 0) (W 1) H (Fd.ainf 1) (cZ K X CZ) (YY K X (W 0) CZ) (ZZ K X (W 0) CZ) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · obtain ⟨φ, hφ, A, hA, hl⟩ := line1' hq Fd hW hR H hX hF O (d := 0) (by norm_num) ![a]
    have h' := cseq_comp h hφ
    rw [act_coarse hI hX, act_coarse hI hX, smul_zero, add_zero] at hl
    have e := tendsto_nhds_unique (l_o1 h' (fun m => D (φ m)) O hX hu (hA h'.hL) hI a)
      (hl.congr fun m => congrArg tT (funext fun s => iteratedFDeriv_one_apply _))
    exact (smul_eq_zero.1 e).resolve_left (by norm_num)
  · obtain ⟨φ, hφ, A, hA, hl⟩ := line1' hq Fd hW hR H hX hF O (d := 1) (by norm_num) ![a, b]
    have h' := cseq_comp h hφ
    have e := tendsto_nhds_unique (l_o2 h' (fun m => D (φ m)) O hX hu (hA h'.hL) hI a b) (hl.congr fun m => congrArg tT (funext fun s => by
      rw [D2_it]
      exact congrArg _ (funext fun r => by fin_cases r <;> rfl)))
    rw [show (fun b a => wZ2 K X (W 1) H a b) = wZ2 K X (W 1) H from funext fun b => funext fun a => wz2_symm j a b] at e
    exact e

end Seq

end YMFlow.M3.Proofs.Retained
