/* Demonstration of object-oriented programming in C */

#include <stddef.h>
extern void * malloc (size_t n);

struct setrep;

struct set {
  struct setrep *objdata;
  void (*insert)(struct setrep **, int);
  int (*lookup)(struct setrep **, int);
};

/* Convenience functions to call the methods */

void set_insert(struct set *p, int i) {
  (*(p->insert))(&p->objdata, i);
}
    
int set_lookup(struct set *p, int i) {
  return (*(p->lookup))(&p->objdata, i);
}

/* Example client function */

int set_client(struct set *p) {
  set_insert(p,3);
  set_insert(p,5);
  set_insert(p,3);
  return set_lookup(p,1) + set_lookup(p,3);
}

/* Instance represented as lists */

struct setrep_list {int key; struct setrep_list *next;};

void set_insert_list(struct setrep **p, int k) {
  struct setrep_list *head = *(struct setrep_list **)p;
  struct setrep_list *new = (struct setrep_list *)malloc(sizeof *new);
  new->key=k;
  new->next=head;
  *p = (struct setrep*)new;
}

int set_lookup_list(struct setrep **p, int k) {
  struct setrep_list *head = *(struct setrep_list **)p;
  while (head!=NULL) {
    if (head->key==k) return 1;
    head=head->next;
  }
  return 0;
}

struct set *set_create_list(void) {
  struct set *p = (struct set *)malloc(sizeof (struct set));
  p->objdata=NULL;
  p->insert= &set_insert_list;
  p->lookup= &set_lookup_list;
  return p;
}

/* Instance represented by array */
#define N 100
struct setrep_array {
  unsigned char bytes[N];
};

void set_insert_array(struct setrep **p, int k) {
  struct setrep_array *a = *(struct setrep_array **)p;
  a->bytes[k]=1;
}

int set_lookup_array(struct setrep **p, int k) {
  struct setrep_array *a = *(struct setrep_array **)p;
  return a->bytes[k];
}

struct set *set_create_array(void) {
  struct set *p = (struct set *)malloc(sizeof (struct set));
  struct setrep_array *a = (struct setrep_array *)malloc(sizeof *a);
  int i;
  for (i=0; i<N; i++) a->bytes[i]=0;
  p->objdata = (struct setrep*)a;
  p->insert= &set_insert_array;
  p->lookup= &set_lookup_array;
  return p;
}

/* main function */
int main(void) {
  struct set *s1 = set_create_list();
  struct set *s2 = set_create_array();
  int n1 = set_client(s1);
  int n2 = set_client(s2);
  return n1-n2;
}

  
    
