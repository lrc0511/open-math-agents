import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
import Mathlib

/-!
A finite-dimensional Golod–Shafarevich argument. For a minimal presentation
the first differential takes each filtration level onto the next one.
The relation map raises the filtration at least once. Rank–nullity on the
two maps suffices, with no infinite series or profinite completion.
-/
namespace SawinGS
open Module LinearMap

theorem growth_contradiction {d r N : ℕ} (hd : 2 ≤ d) (hr : 4*r ≤ d^2)
    (a : ℕ → ℕ) (zero : a 0 = 0) (pos : 0 < a 1) (bound : ∀ n, a n ≤ N)
    (step : ∀ n, d * a (n+1) + 1 ≤ a (n+2) + r * a n) : False := by
  have grow (n : ℕ) : d * a n + 2 ≤ 2 * a (n+1) := by
    induction n with
    | zero => rw [zero,mul_zero,zero_add,zero_add]; exact Nat.le_mul_of_pos_right 2 pos
    | succ n ih =>
      have s := step n
      have le : 2 * r * a n ≤ d * a (n+1) := by
        have x := Nat.mul_le_mul_right (a n) hr
        have y := Nat.mul_le_mul_left d ih
        nlinarith only [x,y,Nat.zero_le d]
      change d * a (n+1) + 2 ≤ 2 * a (n+2)
      nlinarith only [s,le]
  have lower (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have t := grow n
      have := Nat.mul_le_mul_right (a n) hd
      omega
  exact (Nat.not_succ_le_self N) ((lower (N+1)).trans (bound _))

theorem rank_budget {t s d r : ℕ} (count : 4*(t+s+1) ≤ (t-1)^2)
    (lo : t-1 ≤ d) (hi : r ≤ d+s+2) : 2 ≤ d ∧ 4*r ≤ d^2 := by
  have h : 4 ≤ t-1 := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (show t-1 ≤ 3 by omega) 2
    have h2 : 2 ≤ t := by
      by_contra! h2
      have z : t-1 = 0 := by omega
      rw [z] at count
      omega
    omega
  constructor
  · omega
  · have key := Nat.mul_le_mul (Nat.sub_le_sub_right lo 2) (Nat.sub_le_sub_right lo 2)
    have eq : t - 1 - 2 + 2 = t - 1 := by omega
    have eq' : d - 2 + 2 = d := by omega
    have et : t = (t-1) + 1 := by omega
    nlinarith

section Linear
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]

theorem map_dim (f : A →ₗ[k] B) (V : Submodule k A) :
    finrank k (V.map f) + finrank k (V ⊓ f.ker : Submodule k A) = finrank k V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem pi_dim (n : ℕ) (V : Submodule k A) :
    finrank k (Submodule.pi Set.univ (fun _ : Fin n => V)) = n * finrank k V := by
  let e : (Submodule.pi Set.univ (fun _ : Fin n => V)) ≃ₗ[k] (Fin n → V) :=
    { toFun := fun x i => ⟨x.val i, Submodule.mem_pi.mp x.property i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).val, Submodule.mem_pi.mpr fun i _ => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

theorem map_loss (g : A →ₗ[k] B) (V : Submodule k A) :
    finrank k g.range + finrank k V ≤ finrank k (V.map g) + finrank k A := by
  have h := map_dim g V
  have h' := g.finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono (show V ⊓ g.ker ≤ g.ker from inf_le_right)
  omega

theorem filtered_relation_bound {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[k] A) (g : (Fin r → A) →ₗ[k] (Fin d → A))
    (ex : f.ker = g.range) (V : ℕ → Submodule k A)
    (top : V 0 = ⊤) (proper : V 1 ≠ ⊤)
    (first : ∀ n, (Submodule.pi Set.univ (fun _ : Fin d => V n)).map f = V (n+1))
    (second : ∀ n, (Submodule.pi Set.univ (fun _ : Fin r => V n)).map g ≤
      Submodule.pi Set.univ (fun _ : Fin d => V (n+1))) :
    d^2 < 4*r := by
  by_contra! hr
  let a (n : ℕ) := finrank k (A ⧸ V n)
  have dim (n : ℕ) : a n + finrank k (V n) = finrank k A :=
    (V n).finrank_quotient_add_finrank
  have init : a 0 = 0 := by
    have h := dim 0
    rw [top, finrank_top] at h
    omega
  have pos : 0 < a 1 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top] at h
    have := dim 1
    omega
  have rank (j : ℕ) : finrank k (Fin j → A) = j * finrank k A := by
    rw [Module.finrank_pi_fintype]; simp
  have initial := f.finrank_range_add_finrank_ker
  have fst := first 0
  rw [top, Submodule.pi_top, Submodule.map_top, zero_add] at fst
  rw [fst, ex, rank] at initial
  refine growth_contradiction (N := finrank k A) hd hr a init pos (fun n => ?_) ?_
  · have := dim n
    omega
  intro n
  let X := Submodule.pi Set.univ (fun _ : Fin d => V (n+1))
  let Y := Submodule.pi Set.univ (fun _ : Fin r => V n)
  have h := map_dim f X
  rw [show X.map f = V (n+2) from first (n+1), ex, show finrank k X = _ from pi_dim d (V (n+1))] at h
  have q := map_loss g Y
  rw [show finrank k Y = _ from pi_dim r (V n), rank] at q
  have inc : Y.map g ≤ X ⊓ g.range := le_inf (second n)
    ((Submodule.map_mono le_top).trans_eq (Submodule.map_top g))
  have m := Submodule.finrank_mono inc
  have left := congrArg (d * ·) (dim (n+1))
  have right := congrArg (r * ·) (dim n)
  simp only [Nat.mul_add] at left right
  have u := dim 1
  have v := dim (n+2)
  linarith only [initial,h,q,m,left,right,u,v,pos]

end Linear

end SawinGS

/-! Finite Golod–Shafarevich inequality for an augmented algebra.
The two differentials are linear over the algebra, which may be
noncommutative. Filtration compatibility is proved here. -/
namespace SawinGS
open Module LinearMap
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem entries_mul {d : ℕ} (f : (Fin d → A) →ₗ[A] A)
    (W I : Submodule k A) (hi : ∀ x, f x ∈ I)
    (x : Fin d → A) (hx : ∀ i, x i ∈ W) : f x ∈ W * I := by
  have decomp : (∑ i, x i • (Pi.single i (1:A) : Fin d → A)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  exact Submodule.mul_mem_mul (hx i) (hi _)

theorem algebra_relation_bound (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A]
    {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[A] A) (g : (Fin r → A) →ₗ[A] (Fin d → A))
    (ex : f.ker = g.range) (proper : (1:A) ∉ f.range)
    (right : ∀ x y, f x * y ∈ f.range)
    (minimal : ∀ x ∈ f.ker, ∀ i, x i ∈ f.range) : d^2 < 4*r := by
  let I := (f.restrictScalars k).range
  let V (n : ℕ) : Submodule k A := ⊤ * I^n
  have init : V 0 = ⊤ := by simp [V]
  have next (n : ℕ) : V (n+1) = V n * I := by unfold V; rw [pow_succ,mul_assoc]
  have closed (n : ℕ) (x : A) (hx : x ∈ V n) (y : A) : x * y ∈ V n := by
    cases n with
    | zero => rw [init]; trivial
    | succ n =>
      rw [next] at hx ⊢
      refine Submodule.mul_induction_on (C := fun z => z * y ∈ V n * I) hx ?_ ?_
      · intro a ha b hb
        obtain ⟨z,rfl⟩ := hb
        rw [mul_assoc a]
        exact Submodule.mul_mem_mul (M := V n) (N := I) ha (right z y)
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
  have first (n : ℕ) :
      (Submodule.pi Set.univ (fun _ : Fin d => V n)).map (f.restrictScalars k) = V (n+1) := by
    rw [next]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact entries_mul f (V n) I (fun t => ⟨t,rfl⟩) x (fun i => Submodule.mem_pi.mp hx i trivial)
    · apply Submodule.mul_le.mpr
      rintro a ha _ ⟨x,rfl⟩
      refine ⟨a • x, Submodule.mem_pi.mpr (fun i _ => closed n a ha (x i)), ?_⟩
      exact map_smul f a x
  refine filtered_relation_bound hd (f.restrictScalars k) (g.restrictScalars k) ?_ V init ?_ first ?_
  · rw [ker_restrictScalars, range_restrictScalars, ex]
  · have eq := first 0
    rw [init,Submodule.pi_top,Submodule.map_top,zero_add] at eq
    intro h
    apply proper
    change (1:A) ∈ (f.restrictScalars k).range
    rw [eq,h]
    trivial
  intro n
  rintro _ ⟨x,hx,rfl⟩
  apply Submodule.mem_pi.mpr
  intro i _
  rw [next]
  let fi : (Fin r → A) →ₗ[A] A := (LinearMap.proj i).comp g
  exact entries_mul fi (V n) I (fun y => minimal (g y) (by rw [ex]; exact ⟨y,rfl⟩) i)
    x (fun j => Submodule.mem_pi.mp hx j trivial)


end SawinGS

/-! Minimal free covers over a finite 2-group algebra, constructed by
taking a basis of the invariant part of the dual. -/
noncomputable section
namespace SawinGS
open Module LinearMap
abbrev K := ZMod 2
abbrev RingOf (G : Type) [Group G] := MonoidAlgebra K G

variable {G : Type} [Group G]
def aug (G : Type) [Group G] : RingOf G →ₐ[K] K := MonoidAlgebra.lift K K G 1

theorem aug_of (g : G) : aug G (MonoidAlgebra.of K G g) = 1 := by
  rw [aug,MonoidAlgebra.lift_of]; rfl

variable (G) (V : Type) [AddCommGroup V] [Module K V] [Module (RingOf G) V]

def invariantDual : Submodule K (Dual K V) where
  carrier := {φ | ∀ (a : RingOf G) (x : V), φ (a • x) = aug G a * φ x}
  add_mem' := by
    intro f g hf hg a x
    simp only [LinearMap.add_apply,hf a x,hg a x,mul_add]
  zero_mem' := by intro a x; simp
  smul_mem' := by
    intro b φ h a x
    simp only [LinearMap.smul_apply, smul_eq_mul, h a x]
    ring

variable {G V} [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]

theorem invariant_iff (φ : Dual K V) :
    φ ∈ invariantDual G V ↔ ∀ (g : G) (x : V), φ (MonoidAlgebra.of K G g • x) = φ x := by
  constructor
  · intro h g x
    rw [h,aug_of,one_mul]
  intro h a x
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h,aug_of,one_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_mul]
  | smul c a ha => rw [smul_assoc,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

variable [FiniteDimensional K V]

theorem invariant_separator (pgroup : IsPGroup 2 G) (U : Submodule (RingOf G) V) (proper : U ≠ ⊤) :
    ∃ φ : invariantDual G V, φ ≠ 0 ∧ ∀ x ∈ U, φ.val x = 0 := by
  classical
  let W := U.restrictScalars K
  let D := W.dualAnnihilator
  have proper' : W ≠ ⊤ := fun h => proper (top_unique fun x _ =>
    show x ∈ W from h.symm ▸ (show x ∈ (⊤ : Submodule K V) from trivial))
  have dim : 0 < finrank K D := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper')
    rw [finrank_top] at h
    have eq : finrank K W + finrank K D = finrank K V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  have card : Nat.card D = 2 ^ finrank K D := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  letI : Finite D := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  let act (g : G) (φ : D) : D :=
    ⟨{ toFun := fun x => φ.val (MonoidAlgebra.of K G g⁻¹ • x)
       map_add' := by intros; rw [smul_add,map_add]
       map_smul' := by
         intro c x
         rw [← smul_comm c, map_smul]; rfl },
     by
       apply (Submodule.mem_dualAnnihilator _).mpr
       intro x hx
       exact (Submodule.mem_dualAnnihilator _).mp φ.property _ (U.smul_mem _ hx)⟩
  letI : MulAction G D :=
    { smul := act
      one_smul := by
        intro φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (1:G)⁻¹ • x) = φ.val x
        rw [inv_one,map_one,one_smul]
      mul_smul := by
        intro g h φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (g*h)⁻¹ • x) =
          φ.val (MonoidAlgebra.of K G h⁻¹ • MonoidAlgebra.of K G g⁻¹ • x)
        rw [mul_inv_rev,map_mul,mul_smul] }
  have hz : (0:D) ∈ MulAction.fixedPoints G D := by
    intro g
    apply Subtype.ext
    ext x
    rfl
  obtain ⟨φ,hfix,ne⟩ := pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (by rw [card]; exact dvd_pow_self _ dim.ne') hz
  have hφ : φ.val ∈ invariantDual G V := by
    apply (invariant_iff _).mpr
    intro g x
    have eq := congrArg (fun t : D => t.val x) (hfix g⁻¹)
    change φ.val (MonoidAlgebra.of K G (g⁻¹)⁻¹ • x) = φ.val x at eq
    rwa [inv_inv] at eq
  refine ⟨⟨φ.val,hφ⟩, fun h => ne (Subtype.ext ?_),
    fun x hx => (Submodule.mem_dualAnnihilator _).mp φ.property x hx⟩
  exact (congrArg Subtype.val h).symm


end SawinGS
end

namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] (V : Type) [AddCommGroup V] [Module K V]
  [Module (RingOf G) V] [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]
  [FiniteDimensional K V]

theorem free_cover (pgroup : IsPGroup 2 G) :
    ∃ f : (Fin (finrank K (invariantDual G V)) → RingOf G) →ₗ[RingOf G] V,
      Function.Surjective f ∧ ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
  classical
  let D := invariantDual G V
  let d := finrank K D
  let b := Module.finBasis K D
  have vectors (i : Fin d) : ∃ v : V, ∀ φ : D, φ.val v = b.repr φ i := by
    obtain ⟨ψ,hψ⟩ := (Subspace.dualRestrict_surjective (W := D)) (b.coord i)
    obtain ⟨v,hv⟩ := (Module.evalEquiv K V).surjective ψ
    refine ⟨v,fun φ => ?_⟩
    rw [← hv] at hψ
    exact LinearMap.congr_fun hψ φ
  choose v hv using vectors
  let f := Fintype.linearCombination (RingOf G) v
  refine ⟨f, LinearMap.range_eq_top.mp ?_, ?_⟩
  · by_contra bad
    obtain ⟨φ,nz,van⟩ := invariant_separator pgroup f.range bad
    apply nz
    apply b.ext_elem
    intro i
    rw [← hv i, map_zero, Finsupp.zero_apply]
    apply van
    exact ⟨Pi.single i 1, by simp [f, Fintype.linearCombination_apply_single]⟩
  · intro x hx i
    have eq := congrArg (b i).val (LinearMap.mem_ker.mp hx)
    rw [map_zero, show f x = ∑ j, x j • v j from Fintype.linearCombination_apply _ _ _, map_sum] at eq
    have term (j : Fin d) : (b i).val (x j • v j) = aug G (x j) * (b.repr (b i)) j := by
      rw [(b i).property, hv]
    simp only [term, Module.Basis.repr_self, Finsupp.single_apply] at eq
    simpa using eq


end SawinGS

/-! The relation module and explicit inhomogeneous cocycles with trivial
coefficients. All auxiliary cochain spaces use ordinary finite functions. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

abbrev basisElt (g : G) := MonoidAlgebra.of K G g

def extend (b : G → K) : RingOf G →ₗ[K] K :=
  (Finsupp.linearCombination K b).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extend_basis (b : G → K) (g : G) : extend b (basisElt g) = b g := by
  change Finsupp.linearCombination K b (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def twoCycles (G : Type) [Group G] : Submodule K (G × G → K) where
  carrier := {c | ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0}
  add_mem' := by
    intro c e hc he g h j
    simp only [Pi.add_apply]
    linear_combination hc g h j + he g h j
  zero_mem' := by intros g h j; simp
  smul_mem' := by
    intro a c hc g h j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hc g h j

def boundary (G : Type) [Group G] : (G → K) →ₗ[K] (G × G → K) where
  toFun b p := b p.2 - b (p.1*p.2) + b p.1
  map_add' := by intros; ext p; simp; ring
  map_smul' := by intros; ext p; simp; ring

def hTwo (G : Type) [Group G] : ℕ :=
  finrank K ((twoCycles G).map (LinearMap.range (boundary G)).mkQ)

variable {d : ℕ} (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
  (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)

include lift in
theorem rel_mem (g h : G) : basisElt g • t h - t (g*h) + t g ∈ f.ker := by
  rw [mem_ker,map_add,map_sub,map_smul,lift,lift,lift,smul_eq_mul]
  unfold basisElt
  rw [map_mul]
  noncomm_ring

def rel (lift : ∀ g, f (t g) = basisElt g - 1) (g h : G) : f.ker :=
  ⟨_,rel_mem f t lift g h⟩

def relCochain (lift : ∀ g, f (t g) = basisElt g - 1) :
    invariantDual G f.ker →ₗ[K] (G × G → K) where
  toFun φ p := φ.val (rel f t lift p.1 p.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include lift in
theorem rel_cocycle (φ : invariantDual G f.ker) : relCochain f t lift φ ∈ twoCycles G := by
  intro g h j
  have iden : basisElt g • rel f t lift h j - rel f t lift (g*h) j +
      rel f t lift g (h*j) - rel f t lift g h = 0 := by
    apply Subtype.ext
    change basisElt g • (basisElt h • t j - t (h*j) + t h) -
      (basisElt (g*h) • t j - t (g*h*j) + t (g*h)) +
      (basisElt g • t (h*j) - t (g*(h*j)) + t g) -
      (basisElt g • t h - t (g*h) + t g) = 0
    unfold basisElt
    rw [smul_add,smul_sub,map_mul,mul_smul,mul_assoc]
    abel
  have e := congrArg φ.val iden
  rw [map_sub,map_add,map_sub,φ.property,aug_of,one_mul,map_zero] at e
  exact e

theorem extension_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (z : Dual K (Fin d → RingOf G)) (inv : z ∈ invariantDual G (Fin d → RingOf G))
    (x : f.ker) : z x = 0 := by
  have decomp : (∑ i, x.val i • (Pi.single i (1:RingOf G) : Fin d → RingOf G)) = x.val := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inv, minimal _ x.property i, zero_mul]


end SawinGS
end

/-! Inject invariant functionals on the first relation module into
second cohomology. Vanishing means the functional extends invariantly to
the free module, where minimality forces its restriction to be zero. -/
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] {d : ℕ}
    (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
    (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)
    (zero : ∀ x, aug G (f x) = 0)

include lift zero in
theorem invariant_lift (z : Dual K (Fin d → RingOf G))
    (kerInv : ∀ (g : G) (x : f.ker), z (basisElt g • x.val) = z x.val)
    (basisInv : ∀ g h : G, z (basisElt g • t h) = z (t h)) :
    z ∈ invariantDual G (Fin d → RingOf G) := by
  apply (invariant_iff z).mpr
  intro g x
  have step (a : RingOf G) : ∃ y, z (basisElt g • y) = z y ∧
      f y = a - aug G a • (1:RingOf G) := by
    induction a using MonoidAlgebra.induction_on with
    | of h => exact ⟨t h, basisInv g h, by rw [aug_of,one_smul]; exact lift h⟩
    | add a b ha hb =>
      obtain ⟨u,hu,eu⟩ := ha
      obtain ⟨v,hv,ev⟩ := hb
      refine ⟨u+v,by rw [smul_add,map_add,hu,hv,map_add],?_⟩
      rw [map_add,eu,ev,map_add,add_smul]
      abel
    | smul c a ha =>
      obtain ⟨u,hu,eu⟩ := ha
      refine ⟨c • u,by rw [← smul_comm c,map_smul,hu,map_smul],?_⟩
      change (f.restrictScalars K) (c • u) = _
      rw [map_smul,show (f.restrictScalars K) u = _ from eu,map_smul,smul_sub,smul_smul,smul_eq_mul]
  obtain ⟨y,hy,fy⟩ := step (f x)
  rw [zero,zero_smul,sub_zero] at fy
  have h := kerInv g ⟨x-y,by rw [mem_ker,map_sub,fy,sub_self]⟩
  change z (basisElt g • (x-y)) = z (x-y) at h
  rw [smul_sub,map_sub,map_sub,hy] at h
  exact sub_left_inj.mp h

include lift zero in
theorem rel_boundary_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (φ : invariantDual G f.ker) (b : G → K)
    (cob : boundary G b = relCochain f t lift φ) : φ = 0 := by
  obtain ⟨ell,he⟩ := (Subspace.dualRestrict_surjective (W := f.ker.restrictScalars K)) φ.val
  have e (x : f.ker) : ell x.val = φ.val x := LinearMap.congr_fun he x
  let c : G → K := fun g => b g - ell (t g)
  let z := ell + (extend c).comp (f.restrictScalars K)
  have ez (x : f.ker) : z x.val = φ.val x := by
    change ell x.val + extend c (f x.val) = _
    rw [e,mem_ker.mp x.property,map_zero,add_zero]
  have delta (g h : G) :
      z (basisElt g • t h) - z (t (g*h)) + z (t g) = b h - b (g*h) + b g := by
    rw [← map_sub,← map_add]
    exact (ez (rel f t lift g h)).trans (congrFun cob (g,h)).symm
  have e1 : c 1 = 0 := by
    have heq : ell (t 1) = b 1 := by
      have w := (e (rel f t lift 1 1)).trans (congrFun cob (1,1)).symm
      change ell (basisElt (1:G) • t 1 - t (1*1) + t 1) = b 1 - b (1*1) + b 1 at w
      rw [show basisElt (1:G) = 1 from map_one _, one_smul, one_mul, sub_self, zero_add,
        sub_self,zero_add] at w
      exact w
    exact sub_eq_zero.mpr heq.symm
  have eval (g : G) : z (t g) = b g := by
    change ell (t g) + extend c (f (t g)) = _
    have one : extend c 1 = 0 := by
      rw [← show basisElt (1:G) = 1 from map_one _,extend_basis,e1]
    rw [lift,map_sub,extend_basis,one,sub_zero]
    exact add_sub_cancel _ _
  have inv : z ∈ invariantDual G (Fin d → RingOf G) := by
    apply invariant_lift f t lift zero
    · intro g x
      have h := ez (basisElt g • x)
      rw [φ.property,aug_of,one_mul] at h
      exact h.trans (ez x).symm
    · intro g h
      have eq := delta g h
      rw [eval,eval] at eq
      rw [eval]
      exact sub_left_inj.mp (add_right_cancel eq)
  apply Subtype.ext
  ext x
  exact (ez x).symm.trans (extension_zero f minimal z inv x)

include lift zero in
theorem relation_dim_le [Finite G] (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0) :
    finrank K (invariantDual G f.ker) ≤ hTwo G := by
  let q := (boundary G).range.mkQ
  let p := q.comp (relCochain f t lift)
  have hi : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro φ h
    have hz : q (relCochain f t lift φ) = 0 := h
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (boundary G).range).mp hz
    exact rel_boundary_zero f t lift zero minimal φ b hb
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨φ,rfl⟩
  exact ⟨_,rel_cocycle f t lift φ,rfl⟩


end SawinGS

/-! Golod–Shafarevich for finite 2-groups, with dimensions defined using
ordinary cocycles and coboundaries for the trivial module over F₂. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

def characters (G : Type) [Group G] : Submodule K (G → K) where
  carrier := {b | ∀ g h, b (g*h) = b g + b h}
  add_mem' := by
    intro b c hb hc x y
    simp only [Pi.add_apply,hb x y,hc x y]; ring
  zero_mem' := by intro x y; simp
  smul_mem' := by intro a b hb x y; simp only [Pi.smul_apply,hb x y,smul_add]

def hOne (G : Type) [Group G] := finrank K (characters G)

theorem derivation (b : characters G) (a x : RingOf G) :
    extend b.val (a*x) = aug G a * extend b.val x + extend b.val a * aug G x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      change extend b.val (basisElt g * basisElt h) = _
      rw [← map_mul, aug_of, aug_of, one_mul, mul_one]
      change extend b.val (basisElt (g*h)) = extend b.val (basisElt h) + extend b.val (basisElt g)
      rw [extend_basis,extend_basis,extend_basis,b.property,add_comm]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]; ring
    | smul c x hx => rw [mul_smul_comm,map_smul,hx,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add]; ring
  | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring

abbrev augIdeal (G : Type) [Group G] := RingHom.ker (aug G)

theorem chars_le [Finite G] :
    hOne G ≤ finrank K (invariantDual G (augIdeal G)) := by
  let I := augIdeal G
  let L (b : characters G) := (extend b.val).comp (I.restrictScalars K).subtype
  have inv (b : characters G) : L b ∈ invariantDual G I := by
    intro a x
    change extend b.val (a*x.val) = aug G a * extend b.val x.val
    rw [derivation,RingHom.mem_ker.mp x.property,mul_zero,add_zero]
  have eval (b : characters G) (g : G) :
      L b ⟨basisElt g - 1,by change basisElt g - 1 ∈ I; rw [RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]⟩ = b.val g := by
    have h : b.val 1 = 0 := by
      have e := b.property 1 1
      rw [one_mul] at e
      exact (add_left_cancel (show b.val 1 + b.val 1 = b.val 1 + 0 by rw [← e,add_zero]))
    change extend b.val (basisElt g - 1) = _
    rw [map_sub,extend_basis,← show basisElt (1:G) = 1 from map_one _,extend_basis,h,sub_zero]
  have eq (b c : characters G) (h : L b = L c) : b = c := by
    apply Subtype.ext
    funext g
    rw [← eval b g,h,eval]
  have add (b c : characters G) : extend (b+c).val = extend b.val + extend c.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  have smul (a : K) (b : characters G) : extend (a • b).val = a • extend b.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  let e : characters G →ₗ[K] invariantDual G I :=
    { toFun := fun b => ⟨L b,inv b⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        change (extend (b+c).val).comp _ = _
        rw [add]; rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        change (extend (a • b).val).comp _ = _
        rw [smul]; rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := e)
    (fun b c h => eq b c (congrArg Subtype.val h))

theorem finite_two_group [Finite G] (pg : IsPGroup 2 G) (hd : 2 ≤ hOne G) :
    (hOne G)^2 < 4*hTwo G := by
  let I := augIdeal G
  let d := finrank K (invariantDual G I)
  obtain ⟨F,sur,minF⟩ := free_cover I pg
  let f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G := I.subtype.comp F
  have range : f.range = I := by
    rw [show f = I.subtype.comp F from rfl, range_comp_of_range_eq_top _ (range_eq_top.mpr sur),
      Submodule.range_subtype]
  have minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
    intro x hx
    exact minF x (show F x = 0 from Subtype.ext (mem_ker.mp hx))
  have zero (x) : aug G (f x) = 0 := (F x).property
  have exists_t (g : G) : ∃ y, f y = basisElt g - 1 := by
    change basisElt g - 1 ∈ f.range
    rw [range,RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]
  choose t lift using exists_t
  letI : FiniteDimensional K f.ker := inferInstanceAs (FiniteDimensional K (f.ker.restrictScalars K))
  obtain ⟨B,surB,_⟩ := free_cover f.ker pg
  have ex : f.ker = (f.ker.subtype.comp B).range := by
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr surB),Submodule.range_subtype]
  have proper : (1:RingOf G) ∉ f.range := by rw [range,RingHom.mem_ker,map_one]; exact one_ne_zero
  have right (x y) : f x * y ∈ f.range := by rw [range,RingHom.mem_ker,map_mul,zero,zero_mul]
  have le : hOne G ≤ d := chars_le
  exact lt_of_le_of_lt (Nat.pow_le_pow_left le 2)
    ((algebra_relation_bound K (hd.trans le) f _ ex proper right
      (by rw [range]; exact minimal)).trans_le
      (Nat.mul_le_mul_left 4 (relation_dim_le f t lift zero minimal)))


end SawinGS
end

/-! A large elementary quotient forces many quadratic characters.
The Galois form applies this to each finite stage above the genus field. -/
namespace SawinGS
open Module NumberField
open scoped NumberField

theorem elementary_quotient {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (π : G →* H) (sur : Function.Surjective π) (exp : ∀ h : H, h^2 = 1) :
    Nat.card H ≤ 2^hOne G := by
  classical
  have inv (h : H) : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq, exp])
  letI : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun a b => by rw [← inv (a*b),mul_inv_rev,inv b,inv a] }
  letI : Module K (Additive H) :=
    AddCommGroup.zmodModule (n := 2) (fun h => by
      change Additive.ofMul (h.toMul^2) = Additive.ofMul 1
      rw [exp])
  let ψ : Dual K (Additive H) →ₗ[K] characters G :=
    { toFun := fun f => ⟨fun x => f (Additive.ofMul (π x)), by
        intro x y
        dsimp only
        rw [map_mul]
        exact map_add f (Additive.ofMul (π x)) (Additive.ofMul (π y))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective ψ := by
    intro f g eq
    apply LinearMap.ext
    intro h
    obtain ⟨x,hx⟩ := sur h.toMul
    have hfg := congrFun (congrArg Subtype.val eq) x
    change f (Additive.ofMul (π x)) = g (Additive.ofMul (π x)) at hfg
    rwa [hx] at hfg
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at rank
  have card : Nat.card H = 2^finrank K (Additive H) := by
    change Nat.card (Additive H) = _
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  rw [card]
  exact Nat.pow_le_pow_right (by decide) rank

theorem galois_rank {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) : t-1 ≤ hOne Gal(F/E) := by
  have card := elementary_quotient (AlgEquiv.restrictNormalHom M (F := E) (K₁ := F))
    (AlgEquiv.restrictNormalHom_surjective F) exp
  rw [IsGalois.card_aut_eq_finrank] at card
  have cmp : 2^t ≤ 2^(hOne Gal(F/E) + 1) := by
    rw [← size,← Module.finrank_mul_finrank ℚ E M,pow_succ']
    exact Nat.mul_le_mul base card
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

theorem excess_relations {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t s : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (pg : IsPGroup 2 Gal(F/E))
    (budget : 4*(t+s+1) ≤ (t-1)^2) :
    hOne Gal(F/E) + s + 2 < hTwo Gal(F/E) := by
  by_contra! h
  obtain ⟨hd,hr⟩ := rank_budget budget (galois_rank (F := F) base size exp) h
  exact (not_lt_of_ge hr) (finite_two_group pg hd)


end SawinGS

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1.H2 := by
  intro E M F _ _ _ _ _ _ _ _ _ _ _ _ t s base size exp pg budget
  exact ⟨SawinGS.characters Gal(F/E), SawinGS.twoCycles Gal(F/E), SawinGS.boundary Gal(F/E),
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl,
    SawinGS.excess_relations (F:=F) base size exp pg budget⟩
