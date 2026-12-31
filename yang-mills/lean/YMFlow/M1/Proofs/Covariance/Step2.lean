module

public import YMFlow.M1.Proofs.Covariance.Step
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the one-step identity `⟨f, C_K f⟩ = ⟨f, Γ f⟩ + ⟨J*f, C_{K'} J*f⟩`

For a test field `f`, from the Legendre supremum formula for `K` and for `K'` and the variational identities
of Statement 4.9(i). Upper bound: the supremum over `ℓ²` is approached by finitely supported fields, which
are gauge equivalent to fields vanishing on the tree. Lower bound: the free fields `JB + A'`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

section Core

variable {p : BlockParams} {K : Kern}

/-- The decomposition of `2⟨f,A⟩ - ⟨A,KA⟩` along `A = JB + A'`. -/
theorem decomp {R : ℝ} (hV : Fluctuation.Variational p K) (hJ : Lib.Torus.RowB (K.jmap p) R)
    {f : Field ℤ ℝ} (hf : IsTestField f) {A B : Field ℤ ℝ} (hA : FreeL2 p.b A) (hB : Memℓ2 B) :
    2 * l2inner f A - K.pair A A =
      (2 * l2inner ((K.jmap p).transpose.act f) B - (K.prime p).pair B B) +
      (2 * l2inner f (A - (K.jmap p).act B) -
        (K.pair (A - (K.jmap p).act B) (A - (K.jmap p).act B) +
          l2sq (p.Tb (A - (K.jmap p).act B)))) + l2sq (B - p.Tb A) := by
  have hsq := square_identity hV hA hB
  obtain ⟨HB, -, hHB⟩ := memℓ2_bdd hB
  have hJB := (hV.1 B hB).1
  obtain ⟨HJ, -, hHJ⟩ := memℓ2_bdd hJB.1
  obtain ⟨HA', -, hHA'⟩ := memℓ2_bdd (Lib.Misc.memℓ2_sub hA.1 hJB.1)
  have hfs := Lib.Series.testField_summable_link hf
  have h1 : l2inner f A = l2inner f (A - (K.jmap p).act B) + l2inner f ((K.jmap p).act B) := by
    rw [← l2inner_add hfs hHA' hHJ, sub_add_cancel]
  have h2 : l2inner f ((K.jmap p).act B) = l2inner ((K.jmap p).transpose.act f) B :=
    l2inner_act hJ hfs hHB
  rw [h1, h2, hsq]
  ring

theorem tendsto_l2inner_trunc {f A : Field ℤ ℝ} (hf : Summable fun e => |f e|) {H : ℝ}
    (hA : ∀ e, |A e| ≤ H) :
    Filter.Tendsto (fun s : Finset (Link ℤ) => l2inner f (trunc s A)) Filter.atTop
      (nhds (l2inner f A)) := by
  have hu := (summable_mul_bdd hf hA).hasSum
  have h1 : Filter.Tendsto (fun s : Finset (Link ℤ) => ∑ e ∈ s, f e * A e) Filter.atTop
      (nhds (∑' e, f e * A e)) := hu
  refine h1.congr fun s => ?_
  unfold l2inner
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun e he => by simp [trunc, he]
  · intro e he; simp [trunc, he]

theorem step_core {R S : ℝ} (hb : p.b ≠ 0) (hK : Lib.Torus.RowB K S ∧ Lib.Torus.ColB K S) (hs : K.IsSymm)
    (hv : K.VanishesOnGrad) (hV : Fluctuation.Variational p K) (hJ : Lib.Torus.RowB (K.jmap p) R)
    (hJt : ∀ g, IsTestField g → IsTestField ((K.jmap p).transpose.act g))
    (L L' : Field ℤ ℝ → ℝ)
    (hL : ∀ f, IsTestField f → IsLUB
      (Set.range fun A : {A : Field ℤ ℝ // Memℓ2 A} => 2 * l2inner f A.1 - K.pair A.1 A.1) (L f))
    (hL' : ∀ g, IsTestField g → IsLUB
      (Set.range fun B : {B : Field ℤ ℝ // Memℓ2 B} => 2 * l2inner g B.1 - (K.prime p).pair B.1 B.1)
      (L' g))
    {f : Field ℤ ℝ} (hf : IsTestField f) :
    L f = (K.gamma p).pair f f + L' ((K.jmap p).transpose.act f) := by
  have hg : IsTestField ((K.jmap p).transpose.act f) := hJt f hf
  have hfs := Lib.Series.testField_summable_link hf
  have hγ : (K.gamma p).pair f f = gammaSup p K f := (hV.2.2.1 f (Lib.Series.memℓ2_testField hf)).symm
  set Gf : Field ℤ ℝ → ℝ := fun A' => 2 * l2inner f A' - (K.pair A' A' + l2sq (p.Tb A')) with hGf
  have hbdd : BddAbove (Set.range fun A : {A : Field ℤ ℝ // FreeL2 p.b A} => Gf A.1) := by
    refine ⟨L f, ?_⟩
    rintro _ ⟨A, rfl⟩
    have h1 := (hL f hf).1 (Set.mem_range_self (⟨A.1, A.2.1⟩ : {A : Field ℤ ℝ // Memℓ2 A}))
    have h2 := l2sq_nonneg (p.Tb A.1)
    simp only [hGf]
    simp only at h1
    linarith
  have hgam : gammaSup p K f = ⨆ A : {A : Field ℤ ℝ // FreeL2 p.b A}, Gf A.1 := rfl
  -- upper bound, free finitely supported fields
  have hUfree : ∀ A : Link ℤ →₀ ℝ, (∀ e, inTree p.b e → A e = 0) →
      2 * l2inner f ⇑A - K.pair ⇑A ⇑A ≤
        L' ((K.jmap p).transpose.act f) + gammaSup p K f := by
    intro A hA
    have hAfree : FreeL2 p.b ⇑A := ⟨Lib.Poly.memℓ2_finsupp A, hA⟩
    have hB := memℓ2_Tb hb A
    have h := decomp hV hJ hf hAfree hB
    rw [sub_self, Lib.Misc.l2sq_zero, add_zero] at h
    have h1 := (hL' _ hg).1 (Set.mem_range_self (⟨p.Tb ⇑A, hB⟩ : {B : Field ℤ ℝ // Memℓ2 B}))
    have h2 : Gf (⇑A - (K.jmap p).act (p.Tb ⇑A)) ≤ gammaSup p K f := by
      rw [hgam]
      exact le_ciSup hbdd (⟨⇑A - (K.jmap p).act (p.Tb ⇑A), freeL2_sub hAfree (hV.1 _ hB).1⟩ :
        {A : Field ℤ ℝ // FreeL2 p.b A})
    simp only at h1
    simp only [hGf] at h2
    linarith
  -- all finitely supported fields: the axial gauge
  have hUfs : ∀ A : Link ℤ →₀ ℝ, 2 * l2inner f ⇑A - K.pair ⇑A ⇑A ≤
      L' ((K.jmap p).transpose.act f) + gammaSup p K f := by
    intro A
    obtain ⟨φ, hφ⟩ := gauge_exists (b := p.b) (Nat.one_le_iff_ne_zero.2 hb) A
    obtain ⟨A0, hA0def⟩ : ∃ A0 : Link ℤ →₀ ℝ, A0 = A - gradFin φ := ⟨_, rfl⟩
    have hA0 : ∀ e, inTree p.b e → A0 e = 0 := fun e he => by
      rw [hA0def, Finsupp.sub_apply, gradFin_apply, hφ e he, sub_self]
    have hAeq : A = A0 + gradFin φ := by rw [hA0def]; simp
    have h1 := hUfree A0 hA0
    have h2 : l2inner f ⇑(gradFin φ) = 0 := hf.2 φ
    have h3 : K.pair ⇑A ⇑A = K.pair ⇑A0 ⇑A0 := by
      rw [Kern.pair_eq_quad, Kern.pair_eq_quad, hAeq, quad_add_grad hs hv]
    have h4 : l2inner f ⇑A = l2inner f ⇑A0 := by
      obtain ⟨H0, -, hH0⟩ := memℓ2_bdd (Lib.Poly.memℓ2_finsupp A0)
      obtain ⟨H1, -, hH1⟩ := memℓ2_bdd (Lib.Poly.memℓ2_finsupp (gradFin φ))
      have : ⇑A = ⇑A0 + ⇑(gradFin φ) := by rw [hAeq]; rfl
      rw [this, l2inner_add hfs hH0 hH1, h2, add_zero]
    rw [h3, h4]
    exact h1
  -- all square summable fields: density
  have hU : ∀ A : Field ℤ ℝ, Memℓ2 A → 2 * l2inner f A - K.pair A A ≤
      L' ((K.jmap p).transpose.act f) + gammaSup p K f := by
    intro A hA
    obtain ⟨HA, -, hHA⟩ := memℓ2_bdd hA
    have hlim : Filter.Tendsto (fun s : Finset (Link ℤ) =>
        2 * l2inner f (trunc s A) - K.pair (trunc s A) (trunc s A)) Filter.atTop
        (nhds (2 * l2inner f A - K.pair A A)) :=
      ((tendsto_l2inner_trunc hfs hHA).const_mul 2).sub (tendsto_pair_trunc hK.1 hK.2 hA)
    refine le_of_tendsto' hlim fun s => ?_
    have := hUfs (Lib.Misc.truncF s A)
    rwa [truncF_coe] at this
  have hupper : L f ≤ L' ((K.jmap p).transpose.act f) + gammaSup p K f := by
    refine (hL f hf).2 ?_
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact hU A hA
  -- the lower bound
  haveI : Nonempty {A : Field ℤ ℝ // FreeL2 p.b A} := ⟨⟨0, Lib.Misc.memℓ2_zero, fun _ _ => rfl⟩⟩
  have hlower : L' ((K.jmap p).transpose.act f) + gammaSup p K f ≤ L f := by
    have h1 : ∀ A' : {A : Field ℤ ℝ // FreeL2 p.b A}, Gf A'.1 ≤ L f - L' ((K.jmap p).transpose.act f) := by
      intro A'
      have h2 : L' ((K.jmap p).transpose.act f) ≤ L f - Gf A'.1 := by
        refine (hL' _ hg).2 ?_
        rintro _ ⟨⟨B, hB⟩, rfl⟩
        have hAfree : FreeL2 p.b (A'.1 + (K.jmap p).act B) := freeL2_add A'.2 (hV.1 B hB).1
        have h := decomp hV hJ hf hAfree hB
        rw [add_sub_cancel_right] at h
        have h3 := (hL f hf).1 (Set.mem_range_self
          (⟨A'.1 + (K.jmap p).act B, hAfree.1⟩ : {A : Field ℤ ℝ // Memℓ2 A}))
        have h4 := l2sq_nonneg (B - p.Tb (A'.1 + (K.jmap p).act B))
        simp only [hGf] at *
        try simp only at h3 ⊢
        linarith
      linarith
    rw [hgam]
    have := ciSup_le h1
    linarith
  rw [hγ]
  linarith

end Core

end YMFlow.M1.Covariance
