module

public import YMFlow.M2.Proofs.CriticalField.LZ.Sym
import YMFlow.Lib.Graphs.PD1
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Series.Series05
import YMFlow.Lib.Taylor.PG1

/-!
# l.criticalfield, helper: the `log 𝒞` clause of part (iii)

`rest_two_b`: inserting `A^{(1)}` into the Taylor series of `log 𝒞(exp B)` gives `-(CinvOp).logT` at the free
links. Proof: `insert_log` writes the insertion as `-Re (2πi)⁻¹∮ log z PK_n(z)`, over a circle (`exists_circle`)
around the disk of `HData` for `H₀ = 𝒞⁻¹(1)` (`hdata_H0`, symmetric by x.covops `CinvOp.adj = CinvOp` and the
clause `rest_two_a` at `n = 0`) and around `[specLo, specHi]` of `CinvOp`; on the circle the resolvent kernel of
`H₀` is the Fourier inverse `invTI (z - CinvOp)₀` (`isRes_free`: its symbol is invertible by `isUnit_of_numRange`,
the numerical range from l.covariant `PartDom`, Hermitian by x.covops), and the insertions into `𝒞⁻¹` are
`CinvOp₁`, `CinvOp₂` (`rest_two_a`), so `PK_n(z)` is `TKernel.resolvent` (`toKC_PK`); `PartDom` moves the integral
to the circle of `holoC`, and `logT = Re holoC log`.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal ComplexOrder
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem posDef_of_shift {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : (S - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) : S.PosDef := by
  have h1 : ((c₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have := (Matrix.PosDef.one (R := ℂ) (n := ι)).smul hc₀
    convert this using 1
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  have := Matrix.PosDef.posSemidef_add h h1
  rwa [sub_add_cancel] at this

theorem logT_apply {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    O.logT n y y' i j = (O.holoC Complex.log n y y' i j).re := rfl

/-- **The `log 𝒞` clause.** -/
theorem rest_two_b {K : Construction N ε} (hI : M2.Image.Stmt N ε K) {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : M2.CritField.Body K W0 r r') (hB : M2.CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    (hD : M2.Covariant.PartDom)
    (hCov : M2.IsCov (M2.adFree X K.b) (M2.adFree X K.b) (M2.CinvOp K W0 X))
    (hadj : (M2.CinvOp K W0 X).adj = M2.CinvOp K W0 X) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ Pz, (M2.CinvOp K W0 X).IsCovariantWith (M2.adFree X K.b) (M2.adFree X K.b) Pz →
      ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r r' Ustar Cst Lst) (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ)
    (a a' : FreeIdx K.b N) (hp : p.1 = (a.1.link y, a.1.2.2)) (hp' : p'.1 = (a'.1.link y', a'.1.2.2))
    (n : Fin 3) :
    M2.taylorInsert (M2.coarseChart (fun V => Lst V p p') 1) (magA1 X) n =
      -((M2.CinvOp K W0 X).logT n y y' a a') := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hBZ : ∀ n, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CritCoeff.BoundZ K W0 r r' n c₁ C₁ := fun n => by
    obtain ⟨c₁, C₁, hc₁, hZ, -⟩ := hB.2.1 n
    exact ⟨c₁, C₁, hc₁, hZ⟩
  have ep : p = Lib.Graphs.freeOf K.b y a := Subtype.ext hp
  have ep' : p' = Lib.Graphs.freeOf K.b y' a' := Subtype.ext hp'
  -- the insertions into `𝒞⁻¹` on the free coordinates (clause 2a)
  have hIn : ∀ (j : Fin 3) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      hIns K W0 Ustar (magA1 X) j (Lib.Graphs.freeOf K.b y a) (Lib.Graphs.freeOf K.b y' a') = M2.CinvOp K W0 X j y y' a a' :=
    fun j y y' a a' => Lib.Taylor.rest_two_a hI hr hr' hexp hF hB X hX hfam _ _ y y' a a' rfl rfl j
  have hH0 : ∀ (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      critHessZ K W0 1 (Ustar 1) (Lib.Graphs.freeOf K.b y a) (Lib.Graphs.freeOf K.b y' a') = M2.CinvOp K W0 X 0 y y' a a' := by
    intro y y' a a'
    rw [← hIns_zero K W0 Ustar (magA1 X)]
    exact hIn 0 y y' a a'
  have hsym : ∀ p q, critHessZ K W0 1 (Ustar 1) p q = critHessZ K W0 1 (Ustar 1) q p := by
    intro p q
    obtain ⟨⟨y, a⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) K.b hb).surjective p
    obtain ⟨⟨y', a'⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) K.b hb).surjective q
    simp only [Lib.Graphs.freeEquiv_apply]
    rw [hH0, hH0]
    have := congrFun (congrFun (congrFun hadj 0) y) y'
    rw [← this]
    rfl
  obtain ⟨M, ν, cH, c₁, hHD⟩ := hdata_H0 hr' hfam (hBZ 0) hsym
  -- l.covariant for `CinvOp`
  obtain ⟨Pz, hPz⟩ := hCov
  have hPD : ∀ k, (tSymbol Pz 0 k).PosDef := fun k => posDef_of_shift hc₀ (hpos Pz hPz k)
  have hPC : M2.IsPosCov (M2.adFree X K.b) (M2.CinvOp K W0 X) := ⟨Pz, hPz, hadj, hPD⟩
  obtain ⟨hlo, -, -, hnr, hinv, hcont⟩ := hD.2.2.2.2.2.2.1 (FreeIdx K.b N) (M2.adFree X K.b) _ hPC
  obtain ⟨c', ρ, hρ, hρc, hcirc, hball, hin⟩ :=
    exists_circle (hi := (M2.CinvOp K W0 X).specHi) (hlo ⟨a⟩) hHD.hc hHD.hcc
  -- the resolvent on the circle
  have hpt : ∀ z ∈ sphere (c' : ℂ) ρ,
      PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z))
        (fun p q => (hIns K W0 Ustar (magA1 X) 1 p q : ℂ)) (fun p q => (hIns K W0 Ustar (magA1 X) 2 p q : ℂ)) n
        (Lib.Graphs.freeOf K.b y a) (Lib.Graphs.freeOf K.b y' a') = (M2.CinvOp K W0 X).resolvent z n y y' a a' := by
    intro z hz
    have hzn : ‖z - c'‖ = ρ := mem_sphere_iff_norm.1 hz
    have hzoff : ∀ x ∈ Set.Icc (M2.CinvOp K W0 X).specLo (M2.CinvOp K W0 X).specHi, (x : ℂ) ≠ z := by
      intro x hx hxz
      have := hin x hx
      rw [hxz, dist_eq_norm, hzn] at this
      exact lt_irrefl _ this
    obtain ⟨-, hrdec, -, -, -, -⟩ := hHD.res (hcirc z hzn.symm.le)
    have hU : ∀ k, IsUnit (Lib.Series.sym (rowT (M2.CinvOp K W0 X) z) k) := fun k => by
      rw [sym_T hPz z k]
      refine isUnit_of_numRange ?_ (fun v => hnr k v) hzoff
      rw [symbol0_eq hPz k]; exact (hPD k).1
    obtain ⟨Kd, cd, hcd, hKd, hdec⟩ := invTI_dec (hinv z hzoff).1
    have hic : ∀ u, Lib.Misc.icoef (Lib.Series.sym (rowT (M2.CinvOp K W0 X) z)) u =
        KernelC.invTI ((z • TKernelC.one - (M2.CinvOp K W0 X).toC : TKernelC _ _) 0) 0 u := fun u => by
      unfold Lib.Misc.icoef KernelC.invTI; simp only [sub_zero]; rfl
    have hHz : ∀ y y' a a', Lib.Resolvent.zH (critHessZ K W0 1 (Ustar 1)) z (Lib.Graphs.freeOf K.b y a) (Lib.Graphs.freeOf K.b y' a') =
        rowT (M2.CinvOp K W0 X) z (y' - y) a a' := by
      intro y y' a a'
      rw [rowT_apply, Lib.Resolvent.zH, hH0, toC_zero_apply hPz, cov_zero hPz y y']
      congr 1
      by_cases hy : y = y'
      · subst hy
        by_cases ha : a = a'
        · subst ha; simp
        · have : ¬ Lib.Graphs.freeOf K.b y a = Lib.Graphs.freeOf K.b y a' := fun e => ha ((Lib.Graphs.freeOf_inj hb).1 e).2
          simp [ha, this]
      · have h1 : ¬ y' - y = 0 := fun e => hy (sub_eq_zero.1 e).symm
        have h2 : ¬ Lib.Graphs.freeOf K.b y a = Lib.Graphs.freeOf K.b y' a' := fun e => hy ((Lib.Graphs.freeOf_inj hb).1 e).1
        simp [h1, h2]
    have hR := isRes_free hb (ed_T hPz z) hU hHz hKd hcd fun u i j => by rw [hic]; exact hdec u i j
    have hrK : toKC (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z)) =
        KernelC.invTI ((z • TKernelC.one - (M2.CinvOp K W0 X).toC : TKernelC _ _) 0) := by
      funext y y'
      refine Matrix.ext fun a a' => ?_
      simp only [toKC]
      rw [hR.entC_eq hHD.rs, rFree_freeOf, hic, (invTI_shift _ y y').symm]
    have hk : ∀ j : Fin 3, j ≠ 0 →
        toKC (fun p q => (hIns K W0 Ustar (magA1 X) j p q : ℂ)) = (M2.CinvOp K W0 X).toC j := by
      intro j _
      funext y y'
      refine Matrix.ext fun a a' => ?_
      simp only [toKC, TKernel.toC, KernelM.toC, Matrix.map_apply]
      rw [hIn j y y' a a']
    have hrW : WDE (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z)) :=
      ⟨0, 4 / cH, Lib.Resolvent.rrate (SdC K.b N) M ν cH, hHD.rrate_pos, fun p q => by rw [pow_zero, mul_one]; exact hrdec p q⟩
    have h := toKC_PK hb hrK (hk 1 (by decide)) (hk 2 (by decide)) hrW (wde_hIns hr' hfam (hBZ 1) X hX)
      (wde_hIns hr' hfam (hBZ 2) X hX) n
    exact congrFun (congrFun (congrFun (congrFun h y) y') a) a'
  have hint : (∮ z in C((c' : ℂ), ρ), Complex.log z *
      PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z))
        (fun p q => (hIns K W0 Ustar (magA1 X) 1 p q : ℂ)) (fun p q => (hIns K W0 Ustar (magA1 X) 2 p q : ℂ)) n
        (Lib.Graphs.freeOf K.b y a) (Lib.Graphs.freeOf K.b y' a')) =
      ∮ z in C((c' : ℂ), ρ), Complex.log z * (M2.CinvOp K W0 X).resolvent z n y y' a a' :=
    circleIntegral.integral_congr hρ.le fun z hz => by rw [hpt z hz]
  have hlog : DifferentiableOn ℂ Complex.log {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_log (Or.inl hz)).differentiableWithinAt
  have hC := (hcont Complex.log hlog (c' : ℂ) ρ hρ hball hin n y y' a a').2
  rw [insert_log hr' hfam hBZ hHD hρ hρc hcirc X hX p p' n, ep, ep', hint, hC, logT_apply]

end YMFlow.M2.Proofs.CriticalField
