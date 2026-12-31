module

public import YMFlow.M3.Proofs.FieldEnergyS.SymV
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Taylor.Taylor07

/-!
# l.fieldenergy, Part B: translations by the coarse vectors

The fine vector `v = coarsePt y`. The symmetry `tSym` of the labels, and the covariance of the actions, of `Q`, of `Φ`, of the gauge
kernels and of the critical points under `(V, U) ↦ (translate y V, translate v U)`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-! ## Coarse vectors -/

theorem add_coarse_val (hL : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (y : Pt (Torus Lc)) (α : Dir) :
    ((x + coarsePt hL y) α).val = ((x α).val + b * (y α).val) % (b * Lc) := by
  have h1 : (x + coarsePt hL y) α = (((x α).val + b * (y α).val : ℕ) : ZMod (Lf : ℕ)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [h1, ZMod.val_natCast]
  exact congrArg (_ % ·) hL

theorem add_coarse_mod (hL : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (y : Pt (Torus Lc)) (α : Dir) :
    ((x + coarsePt hL y) α).val % b = (x α).val % b := by
  rw [add_coarse_val, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]

theorem inTreeT_add (hL : (Lf : ℕ) = b * Lc) (e : Link (Torus Lf)) (y : Pt (Torus Lc)) :
    inTreeT b ((e.1 + coarsePt hL y, e.2) : Link (Torus Lf)) ↔ inTreeT b e := by
  have h : ∀ α, (liftPt (e.1 + coarsePt hL y) α) % (b : ℤ) = liftPt e.1 α % (b : ℤ) := fun α => by
    show ((((e.1 + coarsePt hL y) α).val : ℕ) : ℤ) % (b : ℤ) = (((e.1 α).val : ℕ) : ℤ) % (b : ℤ)
    rw [← Int.natCast_mod, ← Int.natCast_mod, add_coarse_mod]
  show inTree b (liftPt (e.1 + coarsePt hL y), e.2) ↔ inTree b (liftPt e.1, e.2)
  unfold inTree
  simp only [h]

theorem inCoarseT_add (hL : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (y : Pt (Torus Lc)) :
    InCoarseT b (x + coarsePt hL y) ↔ InCoarseT b x := by
  refine forall_congr' fun α => ?_
  show ((b : ℕ) : ℤ) ∣ ((((x + coarsePt hL y) α).val : ℕ) : ℤ) ↔ ((b : ℕ) : ℤ) ∣ (((x α).val : ℕ) : ℤ)
  rw [Int.natCast_dvd_natCast, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, add_coarse_mod]

theorem cellT_add (hL : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (y : Pt (Torus Lc)) :
    M2.cellT b Lc (x + coarsePt hL y) = M2.cellT b Lc x + y := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  funext α
  show ((((x + coarsePt hL y) α).val / b : ℕ) : ZMod (Lc : ℕ)) = (((x α).val / b : ℕ) : ZMod (Lc : ℕ)) + y α
  rw [add_coarse_val, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.add_mul_div_left _ _ hb, Nat.cast_add,
    ZMod.natCast_zmod_val]

/-! ## The symmetry -/

/-- The shift of the links. -/
def shL (v : Pt (Torus Lf)) : Link (Torus Lf) ≃ Link (Torus Lf) := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)

/-- The matrix of a permutation. -/
def pMat {I : Type} (e : I ≃ I) : Matrix I I ℝ := fun i j => if j = e i then 1 else 0

theorem pMat_orth {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ I) : (pMat e).transpose * pMat e = 1 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
  · rw [Matrix.transpose_apply, Matrix.one_apply]
    unfold pMat
    rw [Equiv.apply_symm_apply, if_pos rfl, one_mul]
    by_cases h : j = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  · intro i _ hi
    rw [Matrix.transpose_apply]
    unfold pMat
    rw [if_neg fun h => hi (by rw [h, Equiv.symm_apply_apply]), zero_mul]
  · simp

theorem pMat_sum {I : Type} [Fintype I] (e : I ≃ I) (i : I) (f : I → ℝ) : ∑ j, pMat e i j * f j = f (e i) := by
  unfold pMat
  simp

theorem pMat_ne {I : Type} (e : I ≃ I) {i j : I} (h : pMat e i j ≠ 0) : j = e i := by
  unfold pMat at h
  by_contra h'
  exact h (if_neg h')

/-- **The translation as a symmetry of the labels.** -/
def tSym (N : ℕ) (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) : LSym b Lf N where
  O := pMat (Equiv.prodCongr (shL (coarsePt hL y)) (Equiv.refl _))
  Q := pMat (Equiv.prodCongr (Equiv.addRight (coarsePt hL y)) (Equiv.refl _))
  σ := ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj ((shL (coarsePt hL y)).symm e)
  hO := pMat_orth _
  hQ := pMat_orth _
  tree i j h := by rw [pMat_ne _ h]; exact (not_congr (inTreeT_add hL i.1 y)).symm
  coarse φ ψ h := by rw [pMat_ne _ h]; exact (not_congr (inCoarseT_add hL φ.1 y)).symm
  hσ i := by
    have h1 : ∑ j, pMat (Equiv.prodCongr (shL (coarsePt hL y)) (Equiv.refl _)) i j • atLink j.1 (lieBasis N j.2) =
        atLink (shL (coarsePt hL y) i.1) (lieBasis N i.2) := by
      unfold pMat
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    rw [h1]
    funext e
    show atLink i.1 (lieBasis N i.2) ((shL (coarsePt hL y)).symm e) = _
    unfold atLink
    by_cases h : e = shL (coarsePt hL y) i.1
    · rw [h, Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [← h', Equiv.apply_symm_apply])]

theorem tSym_σ (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (A : Field (Torus Lf) (Lie N)) (e) :
    (tSym N hL y).σ A (shL (coarsePt hL y) e) = A e := by
  show A ((shL (coarsePt hL y)).symm _) = _
  rw [Equiv.symm_apply_apply]

theorem expMul_translate (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (A : Field (Torus Lf) (Lie N))
    (U : Field (Torus Lf) (SU N)) :
    expMul A (translate (coarsePt hL y) U) = translate (coarsePt hL y) (expMul ((tSym N hL y).σ A) U) := by
  funext e
  show expSU (A e) * _ = expSU ((tSym N hL y).σ A (shL (coarsePt hL y) e)) * _
  rw [tSym_σ]
  rfl

/-! ## The functions of the fields -/

theorem shift_periodic (v x : Pt (Torus Lf)) (U : Field (Torus Lf) (SU N)) :
    translate (liftPt x) (periodic Lf (translate v U)) = translate (liftPt (x + v)) (periodic Lf U) := by
  have h1 : translate v U = translate (proj Lf (liftPt v)) U := by rw [YMFlow.Lib.Torus.proj_liftPt]
  rw [h1, YMFlow.Lib.Torus.periodic_translate]
  have h2 : translate (liftPt x) (translate (liftPt v) (periodic Lf U)) = translate (liftPt x + liftPt v) (periodic Lf U) := by
    funext e; simp only [translate, add_assoc]
  rw [h2]
  refine YMFlow.Lib.Torus.translate_periodic_congr Lf ?_ U
  rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Torus.proj_liftPt, YMFlow.Lib.Torus.proj_liftPt, YMFlow.Lib.Torus.proj_liftPt]

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem onX_translate (W : LocalTerms N c Cj) (v : Pt (Torus Lf)) (χ : Pt (Torus Lf) → Prop) (U : Field (Torus Lf) (SU N)) :
    YMFlow.Lib.Critical.onX W (fun x => χ (x + v)) (translate v U) = YMFlow.Lib.Critical.onX W χ U := by
  unfold YMFlow.Lib.Critical.onX
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
  have h1 : ∀ S, YMFlow.Lib.Torus.tTerm W.a Lf x S (translate v U) = YMFlow.Lib.Torus.tTerm W.a Lf (x + v) S U := fun S => by
    unfold YMFlow.Lib.Torus.tTerm; rw [shift_periodic]
  simp only [h1]
  rfl

theorem onTorus_translate (W : LocalTerms N c Cj) (v : Pt (Torus Lf)) (U : Field (Torus Lf) (SU N)) :
    W.onTorus (translate v U) = W.onTorus U := by
  rw [← YMFlow.Lib.Critical.onX_true, ← YMFlow.Lib.Critical.onX_true]
  exact onX_translate W v (fun _ => True) U

variable {ε : ℝ}

theorem qLocal_translate (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (y : Pt (Torus Lc)) (U : Field (Torus Lf) (SU N))
    (f : Link (Torus Lc)) : K.qLocal (translate (coarsePt hL y) U) f = K.qLocal U ((f.1 + y, f.2) : Link (Torus Lc)) := by
  have h0 : ∀ z : Pt (Torus Lc), proj Lf (coarseZ K.b (liftPt z)) = coarsePt hL z := fun z => by
    have := YMFlow.Lib.Taylor.coarsePt_add_proj hL 0 (liftPt z)
    rw [zero_add, YMFlow.Lib.Torus.proj_liftPt, YMFlow.Lib.Graphs.coarsePt_zero, zero_add] at this
    exact this.symm
  have h1 : translate (coarsePt hL y) U = translate (proj Lf (coarseZ K.b (liftPt y))) U := by rw [h0]
  unfold Construction.qLocal
  rw [h1, YMFlow.Lib.Torus.periodic_translate]
  have h2 : translate (coarseZ K.b (liftPt f.1)) (translate (coarseZ K.b (liftPt y)) (periodic Lf U)) =
      translate (coarseZ K.b (liftPt f.1) + coarseZ K.b (liftPt y)) (periodic Lf U) := by
    funext e; simp only [translate, add_assoc]
  rw [h2]
  refine congrArg (K.q f.2) (YMFlow.Lib.Torus.translate_periodic_congr Lf ?_ U)
  rw [YMFlow.Lib.Misc.proj_add, h0 (f.1 + y), h0]
  have := YMFlow.Lib.Taylor.coarsePt_add_proj hL f.1 (liftPt y)
  rw [YMFlow.Lib.Torus.proj_liftPt] at this
  exact this.symm

theorem torusPhi_translate (K : Construction N ε) (W0 : LocalAction N c Cj) (hL : (Lf : ℕ) = K.b * Lc) (y : Pt (Torus Lc))
    (U : Field (Torus Lf) (SU N)) (V : Field (Torus Lc) (SU N)) :
    torusPhi K W0 (translate (coarsePt hL y) U) (translate y V) = torusPhi K W0 U V := by
  unfold torusPhi
  rw [onTorus_translate]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight y) (Equiv.refl _)) _ _ fun f => ?_
  rw [qLocal_translate]
  rfl

/-! ## The gauge kernels -/

theorem single_add {D D' : DecidableEq (Pt (Torus Lf))} (a v x : Pt (Torus Lf)) (Z : Lie N) :
    @Pi.single (Pt (Torus Lf)) (fun _ => Lie N) _ D (a + v) Z (x + v) =
      @Pi.single (Pt (Torus Lf)) (fun _ => Lie N) _ D' a Z x := by
  obtain rfl : D = D' := Subsingleton.elim _ _
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : x = a
  · rw [if_pos h, if_pos (congrArg (· + v) h)]
  · rw [if_neg h, if_neg fun h' => h (add_right_cancel h')]

theorem dker_translate (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (U : Field (Torus Lf) (SU N))
    (A : Field (Torus Lf) (Lie N)) (i : FLabT Lf N) (φ : GLabT Lf N) :
    gaugeDKer (translate (coarsePt hL y) U) A i φ =
      gaugeDKer U ((tSym N hL y).σ A) (shL (coarsePt hL y) i.1, i.2) (φ.1 + coarsePt hL y, φ.2) := by
  have h2 : (shL (coarsePt hL y) i.1).tgt = i.1.tgt + coarsePt hL y := add_right_comm _ _ _
  unfold gaugeDKer gaugeDerivD
  congr 2
  funext s
  rw [expMul_translate]
  unfold gaugeAct
  beta_reduce
  rw [h2]
  refine congrArg logSU (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) (congrArg _ ?_)) rfl)
  · exact congrArg (fun z => expSU (-s • z)) (single_add _ _ _ _).symm
  · exact congrArg (fun z => expSU (-s • z)) (single_add _ _ _ _).symm

theorem gcov_translate {TT : Type} {tg : GaugeTarget (Torus Lf) N TT} {G : GaugeKernels (Torus Lf) N TT} {δ c : ℝ}
    {C : ℕ → ℝ} (hL : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) {U : Field (Torus Lf) (SU N)}
    (hG : IsGaugeCondOn (InCoarseT b (L := Lf)) tg δ c C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
    (htg : ∀ τ, tg.comp (tg.shift (coarsePt hL y) τ) ↔ tg.comp τ) :
    GCov (tSym N hL y) tg G U (translate (coarsePt hL y) U) where
  D := Eventually.of_forall fun A i φ => by
    have h1 : ∀ ψ, ∑ j, (tSym N hL y).O i j * gaugeDKer U ((tSym N hL y).σ A) j ψ =
        gaugeDKer U ((tSym N hL y).σ A) (shL (coarsePt hL y) i.1, i.2) ψ := fun ψ => pMat_sum _ i _
    simp only [h1]
    rw [dker_translate]
    have h2 := pMat_sum (Equiv.prodCongr (Equiv.addRight (coarsePt hL y)) (Equiv.refl (LieIdx N))) φ
      fun ψ => gaugeDKer U ((tSym N hL y).σ A) (shL (coarsePt hL y) i.1, i.2) ψ
    refine h2.symm.trans (Finset.sum_congr rfl fun ψ _ => mul_comm _ _)
  k := by
    refine ⟨fun τ τ' => if τ' = tg.shift (coarsePt hL y) τ then 1 else 0, fun τ hτ i => ?_⟩
    rw [(hG U hU).2.2.2.1 _ (YMFlow.Lib.Critical.inCoarseT_cp hL y) τ i, tsum_eq_single (tg.shift (coarsePt hL y) τ)]
    · rw [if_pos ((htg τ).2 hτ)]
      refine (pMat_sum (Equiv.prodCongr (shL (coarsePt hL y)) (Equiv.refl (LieIdx N))) i
        fun j => G.k U (tg.shift (coarsePt hL y) τ) j).symm.trans ?_
      refine (one_mul _).symm.trans (congrArg (· * _) ?_)
      exact (if_pos rfl).symm
    · intro τ' h
      have h0 : (if τ' = tg.shift (coarsePt hL y) τ then (1 : ℝ) else 0) = 0 := if_neg h
      beta_reduce
      rw [h0]
      split_ifs
      · exact zero_mul _
      · rfl

/-! ## The critical points -/

theorem critical_translate (K : Construction N ε) (W0 : LocalAction N c Cj) (hL : (Lf : ℕ) = K.b * Lc) {r : ℝ} (y : Pt (Torus Lc))
    {U : Field (Torus Lf) (SU N)} {V : Field (Torus Lc) (SU N)} (h : IsCriticalT K W0 r V U) :
    IsCriticalT K W0 r (translate y V) (translate (coarsePt hL y) U) := by
  refine ⟨hL, ⟨fun e he => h.2.1.1 _ ((inTreeT_add hL e y).2 he), fun e he =>
    h.2.1.2 _ ((not_congr (inTreeT_add hL e y)).2 he)⟩, fun e he X => ?_⟩
  refine (h.2.2 (shL (coarsePt hL y) e) ((not_congr (inTreeT_add hL e y)).2 he) X).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  show torusPhi K W0 _ _ = torusPhi K W0 _ _
  rw [expMul_translate, torusPhi_translate]
  congr 2
  funext f
  obtain ⟨f, rfl⟩ := (shL (coarsePt hL y)).surjective f
  rw [tSym_σ]
  simp only [Pi.smul_apply]
  congr 1
  unfold atLink
  by_cases hf : f = e
  · rw [hf, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hf, Pi.single_eq_of_ne fun h' => hf ((shL (coarsePt hL y)).injective h')]

end YMFlow.M3.Proofs.FieldEnergyS
